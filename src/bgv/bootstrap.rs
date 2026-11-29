use std::cell::LazyCell;

use feanor_math::algorithms::int_factor::is_prime_power;
use feanor_math::assert_el_eq;
use feanor_math::delegate::DelegateRing;
use feanor_math::group::AbelianGroupStore;
use feanor_math::serialization::SerializableElementRing;
use tracing::{Level, event};

use crate::bgv::eval::{AsBGVPlaintext, EncodedBGVPlaintextRing, EncodedBGVPlaintextRingBase};
use crate::bgv::modswitch::*;
use crate::bgv::noise_estimator::CiphertextDescriptor;
use crate::bgv::*;
use crate::circuit::bound::BoundCircuit;
use crate::filename_keys;
use crate::lin_transform::{composite, pow2};
use crate::number_ring::galois::*;
use crate::poly_eval::digit_extract::DigitExtract;
use crate::poly_eval::digit_extract::bound::BoundDigitExtract;

/// Precomputed public data that is required to bootstrap BGV ciphertexts
/// over a fixed plaintext and ciphertext ring.
pub struct ThinBootstrapper<Inst, Strategy>
where
    Inst: BGVInstantiation,
    Strategy: BGVModswitchStrategy<Inst>,
{
    modswitch_strategy: Strategy,
    /// defined over `R/p^rR, ..., R/p^eR`
    digit_extract: BoundDigitExtract<PlaintextRing<Inst>>,
    /// defined over (the encoded version of) `R/p^rR`
    slots_to_coeffs_thin: BoundCircuit<EncodedBGVPlaintextRing<Inst>>,
    /// defined over (the encoded version of) `R/p^eR`
    coeffs_to_slots_thin: BoundCircuit<EncodedBGVPlaintextRing<Inst>>,
    tmp_coprime_modulus_plaintext: PlaintextRing<Inst>,
    slots_to_coeffs_rns_factors: usize,
}

impl<Inst, Strategy> ThinBootstrapper<Inst, Strategy>
where
    Inst: BGVInstantiation,
    Strategy: BGVModswitchStrategy<Inst>,
    CiphertextRing<Inst>: Clone,
{
    /// Creates a new [`ThinBootstrapper`]. In many cases, it is easier to create
    /// a [`ThinBootstrapper`] using [`ThinBootstrapper::build_pow2()`] or
    /// [`ThinBootstrapper::build_odd()`].
    ///
    /// Bootstrapping for BFV consists of the following steps.
    ///  - **Slots-to-Coeffs**: Move the values stored in the slots of the input ciphertext into its
    ///    coefficients
    ///  - **Mod-switch**: Modulus-switches the ciphertext to an intermediate plaintext modulus
    ///    `p^e`. This means the ciphertext now can be used as a plaintext.
    ///  - **Noisy expansion**: Converts the modulus-switched ciphertext into a low-noise
    ///    ciphertext, which encrypts the same coefficients as the the modulus-switched ciphertext,
    ///    plus some noise. This requires an encryption of the secret key.
    ///  - **Coeffs-to-Slots**: Moves the coefficients (with noise) into the slots of the
    ///    ciphertext.
    ///  - **Digit Extraction**: Removes the noise from the encoded values and scales them down.
    ///
    /// The parameters are as follows:
    ///  - `instantiation` describes the scheme whose ciphertexts are to be bootstrapped
    ///  - `C` is the ciphertext ring over which a to-be-bootstrapped input ciphertext should be
    ///    defined
    ///  - `slots_to_coeffs_thin` is the circuit which is used to compute the Slots-to-Coeffs
    ///    transform. It must be defined over the plaintext ring of the scheme with modulus `t`.
    ///  - `coeffs_to_slots_thin` is the circuit which is used to compute the Coeffs-to-Slots
    ///    transform. It must be defined over the plaintext ring of the scheme with modulus `p^e`.
    ///  - `digit_extract` is the function used for digit extraction. It must be defined over the
    ///    plaintext rings with moduli `p^r, ..., p^e`, and its first and last ring must match the
    ///    rings of `slots_to_coeffs_thin` resp. `coeffs_to_slots_thin`.
    ///  - `slots_to_coeffs_rns_factors` is the number of RNS factors to use when computing the
    ///    Slots-to-Coeffs transform. More concretely, since the result of the Slots-to-Coeffs
    ///    transform does not have to have any noise budget left, the input ciphertext can be
    ///    mod-switched to a lower modulus ciphertext ring before the Slots-to-Coeffs transform,
    ///    which will improve performance of the Slots-to-Coeffs transform. Since BGV uses hybrid
    ///    key-switching, this can be quite low, and just has to be large enough to accomodate the
    ///    noise growth caused by the Slots-to-Coeffs transform.
    ///
    /// The parameters corresponding to the plaintext space (i.e. `t = p^r`) are
    /// implicitly given through the rings of the `digit_extract` parameter.
    pub fn create(
        instantiation: &Inst,
        C_master: CiphertextRing<Inst>,
        slots_to_coeffs_thin: BoundCircuit<PlaintextRing<Inst>>,
        coeffs_to_slots_thin: BoundCircuit<PlaintextRing<Inst>>,
        digit_extract: BoundDigitExtract<PlaintextRing<Inst>>,
        modswitch_strategy: Strategy,
        slots_to_coeffs_rns_factors: usize,
    ) -> Self {
        assert!(
            slots_to_coeffs_thin.ring().get_ring() == digit_extract.ring_for_exponent(digit_extract.r()).get_ring(),
            "Slots-to-Coeffs must be defined over the plaintext ring with modulus p^r"
        );
        assert!(
            coeffs_to_slots_thin.ring().get_ring() == digit_extract.ring_for_exponent(digit_extract.e()).get_ring(),
            "Coeffs-to-Slots must be defined over the plaintext ring with modulus p^e"
        );
        let tmp_coprime_modulus_plaintext = instantiation.create_plaintext_ring(ZZbig.add(
            ZZbig.pow(ZZbig.clone_el(digit_extract.p()), digit_extract.e()),
            ZZbig.one(),
        ));
        Self {
            coeffs_to_slots_thin: encode_circuit(coeffs_to_slots_thin, C_master.clone()),
            slots_to_coeffs_thin: encode_circuit(slots_to_coeffs_thin, C_master),
            digit_extract,
            slots_to_coeffs_rns_factors,
            modswitch_strategy,
            tmp_coprime_modulus_plaintext,
        }
    }

    /// Creates a new [`ThinBootstrapper`] for BFV instantiated over a power-of-two cyclotomic
    /// number ring. This function makes good default choices for the algorithms used in the
    /// various steps of bootstrapping.
    ///
    /// Parameters:
    ///  - `instantiation` describes the scheme whose ciphertexts are to be bootstrapped.
    ///  - `P` is the plaintext ring which the input ciphertext encrypts an element from. Its
    ///    modulus `t` should be a power of a prime, i.e. `t = p^r`.
    ///  - `C` is the ciphertext ring over which a to-be-bootstrapped input ciphertext should be
    ///    defined.
    ///  - `v` is the number of digits to remove. In other words, during bootstrapping the noise is
    ///    removed from an intermediate "noisy decryption" using a rounded division by `p^v`. Hence,
    ///    `p^v/2` should be larger than the expected magnitude of the noise, after
    ///    modulus-switching to `p^e` with `e = v + r`.
    ///  - `digit_extract_error_bound` allows to give a tighter bound on the noise. If `p` is large,
    ///    even with `v = 1` the bound on the noise `p^v/2` is often far from tight. Setting this to
    ///    a tighter bound will enable the use of more efficient digit extraction polynomials. Note
    ///    that if this is set, it is required that `v = 1`. Note that the used digit extraction
    ///    polynomial has degree `e (2 B + 1) - 1`.
    ///  - `lin_transform_max_levels` maximal number of sequential plaintext-ciphertext
    ///    multiplications performed by the linear transform. Higher values can lead to better
    ///    performance, while lower values improve noise growth.
    ///  - `gk_digits` specifies the gadget vector used for Galois keys. This is required to
    ///    estimate the number of RNS factors used for the Slots-to-Coeffs transform.
    ///  - `strategy` is the modulus-switching strategy to use when evaluating the digit extraction
    ///    circuits during bootstrapping.
    ///  - `cache_dir` specifies a directory to load and store precomputed data. If it is `None`, no
    ///    data will be read or written, but always computed from scratch.
    #[instrument(skip_all)]
    pub fn build_pow2(
        instantiation: &Inst,
        P: &PlaintextRing<Inst>,
        C_master: &CiphertextRing<Inst>,
        v: usize,
        digit_extract_error_bound: Option<i64>,
        lin_transform_max_levels: usize,
        _gk_digits: &RNSGadgetVectorDigitIndices,
        strategy: Strategy,
        cache_dir: Option<&str>,
    ) -> Self
    where
        Inst::PlaintextRing: SerializableElementRing,
        Inst::CiphertextRing: Clone,
    {
        let log2_m = ZZi64
            .abs_log2_ceil(&(instantiation.number_ring().galois_group().m() as i64))
            .unwrap();
        assert_eq!(instantiation.number_ring().galois_group().m(), 1 << log2_m);

        let t = int_cast(
            P.base_ring().integer_ring().clone_el(P.base_ring().modulus()),
            ZZbig,
            P.base_ring().integer_ring(),
        );
        let (p, r) = is_prime_power(&ZZbig, &t).unwrap();
        let e = r + v;
        event!(Level::INFO, p = %&ZZbig.format(&p), e = e, r = r, v = v);

        let plaintext_ring = |k: usize| instantiation.create_plaintext_ring(ZZbig.pow(ZZbig.clone_el(&p), k));
        // rings are not necessarily `Clone`, so we create the rings that are owned by multiple
        // objects multiple times; the bound objects only check for equality, so this is fine
        let intermediate_plaintext_ring = plaintext_ring(e);
        let base_plaintext_ring = plaintext_ring(r);

        let hypercube = HypercubeStructure::default_pow2_hypercube(
            intermediate_plaintext_ring.acting_galois_group(),
            ZZbig.clone_el(&p),
        );
        let H = LazyCell::new(|| HypercubeIsomorphism::new(&intermediate_plaintext_ring, &hypercube, cache_dir));
        let base_H = LazyCell::new(|| H.change_modulus(&base_plaintext_ring));

        let m = intermediate_plaintext_ring.number_ring().galois_group().m();
        let cost_model = instantiation.cost_model();
        let slots_to_coeffs = BoundCircuit::create_cached(
            plaintext_ring(r),
            &filename_keys![slots2coeffs, m: m, p: &p, r: r, lvl: lin_transform_max_levels, cm: &cost_model],
            cache_dir,
            || pow2::slots_to_coeffs_thin(&base_H, lin_transform_max_levels, &cost_model),
        );
        let coeffs_to_slots = BoundCircuit::create_cached(
            plaintext_ring(e),
            &filename_keys![coeffs2slots, m: m, p: &p, e: e, lvl: lin_transform_max_levels, cm: &cost_model],
            cache_dir,
            || pow2::coeffs_to_slots_thin(&H, lin_transform_max_levels, &cost_model),
        );
        let digit_extract = BoundDigitExtract::new_default(
            (r..=e).map(plaintext_ring).collect(),
            &H,
            digit_extract_error_bound,
            cache_dir,
        );

        // a ciphertext that was just modulus-switched down has noise of canonical norm about
        // `t |s|_can`, which we bound by `t` times the expansion factor of the ring; the
        // Slots-to-Coeffs transform then multiplies this by its noise expansion factor, and the
        // result must still fit into the ciphertext modulus - note that we don't need any noise
        // budget left after the transform
        let min_rns_factor_log2 = C_master
            .base_ring()
            .as_iter()
            .map(|rns_factor| *rns_factor.modulus() as i64)
            .map(|rns_factor| (rns_factor as f64).log2())
            .min_by(f64::total_cmp)
            .unwrap();
        let log2_can_norm_plaintext =
            ZZbig.abs_log2_ceil(&t).unwrap() as f64 + P.number_ring().coeff_basis_product_expansion_factor().log2();
        let slots_to_coeffs_rns_factors = ((slots_to_coeffs.total_mul_depth(0) as f64 * (log2_can_norm_plaintext + 1.))
            / min_rns_factor_log2)
            .ceil() as usize;

        return Self::create(
            instantiation,
            C_master.clone(),
            slots_to_coeffs,
            coeffs_to_slots,
            digit_extract,
            strategy,
            slots_to_coeffs_rns_factors,
        );
    }

    /// Creates a new [`ThinBootstrapper`] for BFV instantiated over an odd cyclotomic
    /// number ring. This function makes good default choices for the algorithms used in the
    /// various steps of bootstrapping.
    ///
    /// Parameters:
    ///  - `instantiation` describes the scheme whose ciphertexts are to be bootstrapped.
    ///  - `P` is the plaintext ring which the input ciphertext encrypts an element from. Its
    ///    modulus `t` should be a power of a prime, i.e. `t = p^r`.
    ///  - `C` is the ciphertext ring over which a to-be-bootstrapped input ciphertext should be
    ///    defined.
    ///  - `v` is the number of digits to remove. In other words, during bootstrapping the noise is
    ///    removed from an intermediate "noisy decryption" using a rounded division by `p^v`. Hence,
    ///    `p^v/2` should be larger than the expected magnitude of the noise, after
    ///    modulus-switching to `p^e` with `e = v + r`.
    ///  - `digit_extract_error_bound` allows to give a tighter bound on the noise. If `p` is large,
    ///    even with `v = 1` the bound on the noise `p^v/2` is often far from tight. Setting this to
    ///    a tighter bound will enable the use of more efficient digit extraction polynomials. Note
    ///    that if this is set, it is required that `v = 1`. Note that the used digit extraction
    ///    polynomial has degree `e (2 B + 1) - 1`.
    ///  - `gk_digits` specifies the gadget vector used for Galois keys. This is required to
    ///    estimate the number of RNS factors used for the Slots-to-Coeffs transform.
    ///  - `lin_transform_max_levels` maximal number of sequential plaintext-ciphertext
    ///    multiplications performed by the linear transform. Higher values can lead to better
    ///    performance, while lower values improve noise growth.
    ///  - `strategy` is the modulus-switching strategy to use when evaluating the digit extraction
    ///    circuits during bootstrapping.
    ///  - `cache_dir` specifies a directory to load and store precomputed data. If it is `None`, no
    ///    data will be read or written, but always computed from scratch.
    #[instrument(skip_all)]
    pub fn build_odd(
        instantiation: &Inst,
        P: &PlaintextRing<Inst>,
        C_master: &CiphertextRing<Inst>,
        v: usize,
        digit_extract_error_bound: Option<i64>,
        lin_transform_max_levels: usize,
        _gk_digits: &RNSGadgetVectorDigitIndices,
        strategy: Strategy,
        cache_dir: Option<&str>,
    ) -> Self
    where
        Inst::PlaintextRing: SerializableElementRing,
        Inst::CiphertextRing: Clone,
    {
        assert!(instantiation.number_ring().galois_group().m() % 2 != 0);

        let t = int_cast(
            P.base_ring().integer_ring().clone_el(P.base_ring().modulus()),
            ZZbig,
            P.base_ring().integer_ring(),
        );
        let (p, r) = is_prime_power(&ZZbig, &t).unwrap();
        let e = r + v;
        event!(Level::INFO, p = %&ZZbig.format(&p), e = e, r = r, v = v);

        let plaintext_ring = |k: usize| instantiation.create_plaintext_ring(ZZbig.pow(ZZbig.clone_el(&p), k));
        // rings are not necessarily `Clone`, so we create the rings that are owned by multiple
        // objects multiple times; the bound objects only check for equality, so this is fine
        let intermediate_plaintext_ring = plaintext_ring(e);
        let base_plaintext_ring = plaintext_ring(r);

        let hypercube = HypercubeStructure::halevi_shoup_hypercube(
            intermediate_plaintext_ring.acting_galois_group(),
            ZZbig.clone_el(&p),
        );
        let H = LazyCell::new(|| HypercubeIsomorphism::new(&intermediate_plaintext_ring, &hypercube, cache_dir));
        let base_H = LazyCell::new(|| H.change_modulus(&base_plaintext_ring));

        let m = intermediate_plaintext_ring.number_ring().galois_group().m();
        let cost_model = instantiation.cost_model();
        let slots_to_coeffs = BoundCircuit::create_cached(
            plaintext_ring(r),
            &filename_keys![slots2coeffs, m: m, p: &p, r: r, lvl: lin_transform_max_levels, cm: &cost_model],
            cache_dir,
            || composite::slots_to_powcoeffs_thin(&base_H, lin_transform_max_levels, &cost_model),
        );
        let coeffs_to_slots = BoundCircuit::create_cached(
            plaintext_ring(e),
            &filename_keys![coeffs2slots, m: m, p: &p, e: e, lvl: lin_transform_max_levels, cm: &cost_model],
            cache_dir,
            || composite::powcoeffs_to_slots_thin(&H, lin_transform_max_levels, &cost_model),
        );
        let digit_extract = BoundDigitExtract::new_default(
            (r..=e).map(plaintext_ring).collect(),
            &H,
            digit_extract_error_bound,
            cache_dir,
        );

        // a ciphertext that was just modulus-switched down has noise of canonical norm about
        // `t |s|_can`, which we bound by `t` times the expansion factor of the ring; the
        // Slots-to-Coeffs transform then multiplies this by its noise expansion factor, and the
        // result must still fit into the ciphertext modulus - note that we don't need any noise
        // budget left after the transform
        let min_rns_factor_log2 = C_master
            .base_ring()
            .as_iter()
            .map(|rns_factor| *rns_factor.modulus() as i64)
            .map(|rns_factor| (rns_factor as f64).log2())
            .min_by(f64::total_cmp)
            .unwrap();
        let log2_can_norm_plaintext =
            ZZbig.abs_log2_ceil(&t).unwrap() as f64 + P.number_ring().coeff_basis_product_expansion_factor().log2();
        let slots_to_coeffs_rns_factors = ((slots_to_coeffs.total_mul_depth(0) as f64 * (log2_can_norm_plaintext + 1.))
            / min_rns_factor_log2)
            .ceil() as usize;

        return Self::create(
            instantiation,
            C_master.clone(),
            slots_to_coeffs,
            coeffs_to_slots,
            digit_extract,
            strategy,
            slots_to_coeffs_rns_factors,
        );
    }
}

impl<Inst, Strategy> ThinBootstrapper<Inst, Strategy>
where
    Inst: BGVInstantiation,
    Strategy: BGVModswitchStrategy<Inst>,
{
    /// Replaces the digit extraction object used by this bootstrapper.
    ///
    /// Panics if `new_digit_extraction` is not defined over the same plaintext rings
    /// as the current digit extraction.
    pub fn with_digit_extraction(self, new_digit_extraction: BoundDigitExtract<PlaintextRing<Inst>>) -> Self {
        assert!(self.digit_extract.same_rings(&new_digit_extraction));
        Self {
            digit_extract: new_digit_extraction,
            ..self
        }
    }

    pub fn r(&self) -> usize { self.digit_extract.e() - self.digit_extract.v() }

    pub fn e(&self) -> usize { self.digit_extract.e() }

    pub fn v(&self) -> usize { self.digit_extract.v() }

    pub fn p(&self) -> &El<BigIntRing> { self.digit_extract.p() }

    /// The plaintext ring w.r.t. which the output of noisy expansion is defined.
    /// This is also used for the coefficients-to-slots transform and at the beginning
    /// of digit extraction.
    pub fn intermediate_plaintext_ring(&self) -> &PlaintextRing<Inst> { self.digit_extract.ring_for_exponent(self.e()) }

    /// The plaintext ring w.r.t. which the input ciphertext is defined.
    pub fn base_plaintext_ring(&self) -> &PlaintextRing<Inst> { self.digit_extract.ring_for_exponent(self.r()) }

    /// The master ciphertext ring. All ciphertexts, including the output of bootstrapping,
    /// will be defined over downscaled version of this ciphertext ring, i.e. following the
    /// usual convention of [`ModulusAwareCiphertext`].
    pub fn master_ciphertext_ring(&self) -> &CiphertextRing<Inst> {
        self.coeffs_to_slots_thin.ring().get_ring().ciphertext_ring()
    }
    /// Returns the sequence of plaintext rings `R/p^rR`, ..., `R/p^eR`, which are
    /// all plaintext rings used at some point during bootstrapping.
    pub fn complete_plaintext_ring_sequence(&self) -> &[PlaintextRing<Inst>] { self.digit_extract.rings() }

    pub fn required_galois_keys(&self) -> Vec<GaloisGroupEl> {
        let galois_group = self.base_plaintext_ring().acting_galois_group();
        let mut result = Vec::new();
        result.extend(self.slots_to_coeffs_thin.required_galois_keys());
        result.extend(self.coeffs_to_slots_thin.required_galois_keys());
        result.extend(self.digit_extract.required_galois_keys());
        result.sort_by_key(|g| galois_group.representative(g));
        result.dedup_by(|g, s| galois_group.eq_el(g, s));
        return result;
    }

    #[instrument(skip_all)]
    fn prepare_input_for_slots_to_coefficients(
        &self,
        ct_dropped_moduli: &RNSFactorIndexList,
        ct: Ciphertext<Inst>,
        gk_digits: &RNSGadgetVectorDigitIndices,
        debug_sk: Option<&SecretKey<Inst>>,
    ) -> (CiphertextRing<Inst>, Ciphertext<Inst>) {
        let P_base = self.base_plaintext_ring();
        let C_master = self.master_ciphertext_ring();
        // First, we mod-switch the input ciphertext so that it only has
        // `self.slots_to_coeffs_rns_factors` many RNS factors
        let input_dropped_rns_factors = {
            assert!(C_master.base_ring().len() - ct_dropped_moduli.len() >= self.slots_to_coeffs_rns_factors);
            let (drop_additional, _) = compute_optimal_special_modulus(
                C_master.get_ring(),
                ct_dropped_moduli,
                C_master.base_ring().len() - ct_dropped_moduli.len() - self.slots_to_coeffs_rns_factors,
                gk_digits,
            );
            drop_additional.union(&ct_dropped_moduli)
        };
        let C_input = Inst::mod_switch_down_C(C_master, &input_dropped_rns_factors);
        let ct_input = Inst::mod_switch_ct(
            P_base,
            &C_input,
            &Inst::mod_switch_down_C(C_master, ct_dropped_moduli),
            ct,
        );
        assert_eq!(C_input.base_ring().len(), self.slots_to_coeffs_rns_factors);

        let sk_input = debug_sk.map(|sk| Inst::mod_switch_sk(&C_input, &C_master, sk));
        if let Some(sk) = &sk_input {
            Inst::dec_println_slots(P_base, &C_input, &ct_input, sk, Some("./cache"));
        }
        return (C_input, ct_input);
    }

    #[instrument(skip_all)]
    fn perform_slots_to_coefficients(
        &self,
        C_input: &CiphertextRing<Inst>,
        ct: Ciphertext<Inst>,
        gks: &[(GaloisGroupEl, KeySwitchKey<Inst>)],
        debug_sk: Option<&SecretKey<Inst>>,
    ) -> Ciphertext<Inst> {
        let P_base = self.base_plaintext_ring();
        let C_master = self.master_ciphertext_ring();
        let dropped_rns_factors = RNSFactorIndexList::missing_from(C_input.base_ring(), C_master.base_ring());
        let never_modswitch = DefaultModswitchStrategy::never_modswitch();
        let result = never_modswitch.evaluate_bound_circuit(
            &self.slots_to_coeffs_thin,
            P_base,
            C_master,
            &[ModulusAwareCiphertext {
                info: CiphertextDescriptor {
                    implicit_scale: P_base.base_ring().clone_el(&ct.implicit_scale),
                    noise: (),
                    sk: SecretKeyDistribution::UniformTernary,
                },
                data: ct,
                dropped_rns_factor_indices: dropped_rns_factors.clone(),
            }],
            None,
            gks,
            debug_sk,
        );
        assert_eq!(1, result.len());
        let result = result.into_iter().next().unwrap();
        debug_assert_eq!(result.dropped_rns_factor_indices, dropped_rns_factors);

        let sk_input = debug_sk.map(|sk| Inst::mod_switch_sk(&C_input, &C_master, sk));
        if let Some(sk) = &sk_input {
            Inst::dec_println(P_base, &C_input, &result.data, sk);
        }
        return result.data;
    }

    #[instrument(skip_all)]
    fn perform_noisy_expansion(
        &self,
        C_input: &CiphertextRing<Inst>,
        ct: Ciphertext<Inst>,
        used_sk: SecretKeyDistribution,
        sparse_sk_encaps: Option<&SparseKeyEncapsulationKey<Inst>>,
        debug_sk: Option<&SecretKey<Inst>>,
    ) -> ModulusAwareCiphertext<Inst, Strategy> {
        let P_base = self.base_plaintext_ring();
        let P_main = self.intermediate_plaintext_ring();
        let C_master = self.master_ciphertext_ring();
        // this is slightly more complicated than in BFV, since we cannot mod-switch to a ciphertext
        // modulus that is not coprime to `t = p^r`. Instead, we first multiply by `p^v`,
        // then mod-switch to `p^e + 1`, and then reduce the shortest lift of the result
        // modulo `p^e`. This will introduce the overflow modulo `p^e + 1` as error in the
        // lower bits, which we will later remove during digit extraction
        let perform_noisy_expansion = |C: &CiphertextRing<Inst>, ct: Ciphertext<Inst>, enc_sk: Ciphertext<Inst>| {
            let ZZbig_to_C = C.inclusion().compose(C.base_ring().can_hom(&ZZbig).unwrap());
            let values_scaled = Ciphertext {
                c0: ZZbig_to_C.mul_map(ct.c0, ZZbig.pow(ZZbig.clone_el(self.p()), self.v())),
                c1: ZZbig_to_C.mul_map(ct.c1, ZZbig.pow(ZZbig.clone_el(self.p()), self.v())),
                implicit_scale: ct.implicit_scale,
            };
            // change to `p^e + 1`
            let (c0, c1) =
                Inst::mod_switch_to_plaintext(P_main, &self.tmp_coprime_modulus_plaintext, &C, values_scaled);
            // reduce modulo `p^e`, which will introduce additional error in the lower digits
            let mod_pe = P_main
                .base_ring()
                .can_hom(self.tmp_coprime_modulus_plaintext.base_ring().integer_ring())
                .unwrap();
            let (c0, c1) = (
                P_main.from_canonical_basis(
                    self.tmp_coprime_modulus_plaintext
                        .wrt_canonical_basis(&c0)
                        .iter()
                        .map(|x| mod_pe.map(self.tmp_coprime_modulus_plaintext.base_ring().smallest_lift(x))),
                ),
                P_main.from_canonical_basis(
                    self.tmp_coprime_modulus_plaintext
                        .wrt_canonical_basis(&c1)
                        .iter()
                        .map(|x| mod_pe.map(self.tmp_coprime_modulus_plaintext.base_ring().smallest_lift(x))),
                ),
            );
            return ModulusAwareCiphertext {
                data: Inst::hom_add_plain(
                    P_main,
                    C_master,
                    &c0,
                    Inst::hom_mul_plain(P_main, C_master, &c1, enc_sk),
                ),
                info: self
                    .modswitch_strategy
                    .info_for_fresh_encryption(P_main, C_master, used_sk),
                dropped_rns_factor_indices: RNSFactorIndexList::empty(),
            };
        };
        let result = if let Some(sparse_sk_encaps) = sparse_sk_encaps {
            let ct_keyswitched = {
                let ct_modswitched = Inst::mod_switch_ct(P_base, &sparse_sk_encaps.C_sparse_sk, &C_input, ct);
                Inst::key_switch(
                    P_base,
                    &sparse_sk_encaps.C_sparse_sk,
                    &sparse_sk_encaps.C_sparse_sk,
                    ct_modswitched,
                    &sparse_sk_encaps.switch_to_sparse_key,
                )
            };
            perform_noisy_expansion(
                &sparse_sk_encaps.C_sparse_sk,
                ct_keyswitched,
                Inst::clone_ct(P_main, C_master, &sparse_sk_encaps.encapsulated_key),
            )
        } else {
            perform_noisy_expansion(&C_input, ct, Inst::enc_sk(P_main, C_master))
        };
        if let Some(sk) = debug_sk {
            Inst::dec_println(P_main, &C_master, &result.data, sk);
        }
        return result;
    }

    #[instrument(skip_all)]
    fn perform_coefficients_to_slots(
        &self,
        ct: ModulusAwareCiphertext<Inst, Strategy>,
        gks: &[(GaloisGroupEl, KeySwitchKey<Inst>)],
        debug_sk: Option<&SecretKey<Inst>>,
    ) -> ModulusAwareCiphertext<Inst, Strategy> {
        let C_master = self.master_ciphertext_ring();
        let P_main = self.intermediate_plaintext_ring();
        let result = self.modswitch_strategy.evaluate_bound_circuit(
            &self.coeffs_to_slots_thin,
            P_main,
            C_master,
            &[ct],
            None,
            gks,
            debug_sk,
        );
        assert_eq!(1, result.len());
        let result = result.into_iter().next().unwrap();
        if let Some(sk) = debug_sk {
            let C_current = Inst::mod_switch_down_C(C_master, &result.dropped_rns_factor_indices);
            Inst::dec_println_slots(
                P_main,
                &C_current,
                &result.data,
                &Inst::mod_switch_sk(&C_current, C_master, sk),
                Some("./cache"),
            );
        }
        return result;
    }

    #[instrument(skip_all)]
    fn perform_digit_extraction(
        &self,
        ct: ModulusAwareCiphertext<Inst, Strategy>,
        rk: &RelinKey<Inst>,
        gks: &[(GaloisGroupEl, KeySwitchKey<Inst>)],
        debug_sk: Option<&SecretKey<Inst>>,
    ) -> ModulusAwareCiphertext<Inst, Strategy> {
        let C_master = self.master_ciphertext_ring();
        let plaintext_rings = self.complete_plaintext_ring_sequence().iter().collect::<Vec<_>>();
        let result = self
            .digit_extract
            .evaluate_bgv::<Inst, Strategy>(
                &self.modswitch_strategy,
                &plaintext_rings,
                C_master,
                ct,
                rk,
                gks,
                debug_sk,
            )
            .0;
        return result;
    }

    /// Performs bootstrapping on thinly packed ciphertexts.
    ///
    /// Parameters are as follows:
    ///  - `ct_dropped_moduli` contains all RNS factor indices of `C_master` that aren't used by
    ///    `ct` (anymore); More concrete, `ct` lives over the ciphertext ring one obtains by
    ///    dropping the RNS factors with these indices from the RNS base of `C_master`
    ///  - `ct` is the ciphertext to bootstrap; It must be thinly packed (i.e. each slot may only
    ///    contain an element of `Z/(t)`), otherwise this function will cause immediate noise
    ///    overflow.
    ///  - `rk` is a relinearization key, to be used for computing products
    ///  - `gks` is a list of Galois keys, to be used for applying Galois automorphisms. This list
    ///    must contain a Galois key for each Galois automorphism listed in
    ///    [`ThinBootstrapper::required_galois_keys()`], but may contain additional Galois keys
    ///  - `debug_sk` can be a reference to a secret key, which is used to print out decryptions of
    ///    intermediate results for debugging purposes. May only be set if `LOG == true`.
    #[instrument(skip_all)]
    pub fn bootstrap_thin<'a>(
        &self,
        ct_dropped_moduli: &RNSFactorIndexList,
        ct: Ciphertext<Inst>,
        rk: &RelinKey<Inst>,
        gks: &[(GaloisGroupEl, KeySwitchKey<Inst>)],
        used_sk: SecretKeyDistribution,
        sk_encaps_data: Option<&SparseKeyEncapsulationKey<Inst>>,
        debug_sk: Option<&SecretKey<Inst>>,
    ) -> ModulusAwareCiphertext<Inst, Strategy>
    where
        Inst: 'a,
    {
        let (C_slots_to_coeffs, ct) = self.prepare_input_for_slots_to_coefficients(
            ct_dropped_moduli,
            ct,
            gks[0].1.gadget_vector_digits(),
            debug_sk,
        );

        let values_in_coefficients = self.perform_slots_to_coefficients(&C_slots_to_coeffs, ct, gks, debug_sk);

        let noisy_decryption = self.perform_noisy_expansion(
            &C_slots_to_coeffs,
            values_in_coefficients,
            used_sk,
            sk_encaps_data,
            debug_sk,
        );

        let noisy_decryption_in_slots = self.perform_coefficients_to_slots(noisy_decryption, gks, debug_sk);

        return self.perform_digit_extraction(noisy_decryption_in_slots, rk, gks, debug_sk);
    }
}

/// Data required for performing thin bootstrapping with sparse key encapsulation.
///
/// Sparse key encapsulation refers to key-switching a ciphertext to a sparse secret key
/// just before homomorphic decryption (which happens at a very low ciphertext modulus,
/// which can offset the security loss due to key sparsity), and thus introduce much less
/// noise that has to be homomorphically removed.
pub struct SparseKeyEncapsulationKey<Inst: BGVInstantiation> {
    /// Ciphertext ring with small modulus, over which encryptions with the
    /// sparse key remain secure.
    pub C_sparse_sk: CiphertextRing<Inst>,
    /// Key-switch key to switch a ciphertext encrypted by the standard key
    /// to a ciphertext encrypted by the sparse key.
    ///
    /// This is defined w.r.t. the switch-to-sparse ciphertext ring, which has
    /// a significantly smaller modulus than the standard ciphertext ring. This
    /// is necessary for security.
    pub switch_to_sparse_key: KeySwitchKey<Inst>,
    /// An encryption of the sparse secret key (mapped into the plaintext ring
    /// by taking a shortest lift to `R`) w.r.t. the standard secret key.
    pub encapsulated_key: Ciphertext<Inst>,
}

impl<Params> SparseKeyEncapsulationKey<Params>
where
    Params: BGVInstantiation,
{
    pub fn create<R: CryptoRng + Rng>(
        P: &PlaintextRing<Params>,
        C: &CiphertextRing<Params>,
        C_sparse_sk: CiphertextRing<Params>,
        sparse_sk: SecretKey<Params>,
        standard_sk: &SecretKey<Params>,
        mut rng: R,
        noise_sigma: f64,
    ) -> Self {
        let switch_to_sparse_key = Params::gen_switch_key(
            P,
            &C_sparse_sk,
            &mut rng,
            &Params::mod_switch_sk(&C_sparse_sk, C, standard_sk),
            &sparse_sk,
            &RNSGadgetVectorDigitIndices::select_digits(C_sparse_sk.base_ring().len(), C_sparse_sk.base_ring().len()),
            noise_sigma,
        );
        let ZZ_to_Pbase = P
            .base_ring()
            .can_hom(P.base_ring().integer_ring())
            .unwrap()
            .compose(P.base_ring().integer_ring().can_hom(&ZZbig).unwrap());
        let sparse_sk_as_plain = P.from_canonical_basis(
            C_sparse_sk
                .wrt_canonical_basis(&sparse_sk)
                .iter()
                .map(|x| ZZ_to_Pbase.map(C_sparse_sk.base_ring().smallest_lift(x))),
        );
        let encapsulated_key = Params::enc_sym(P, C, &mut rng, &sparse_sk_as_plain, standard_sk, noise_sigma);
        SparseKeyEncapsulationKey {
            switch_to_sparse_key,
            encapsulated_key,
            C_sparse_sk,
        }
    }

    pub fn new<R: CryptoRng + Rng>(
        P: &PlaintextRing<Params>,
        C: &CiphertextRing<Params>,
        standard_sk: &SecretKey<Params>,
        C_sparse_rns_factor_count: usize,
        hwt: usize,
        mut rng: R,
        noise_sigma: f64,
    ) -> Self {
        let C_sparse_sk = RingValue::from(C.get_ring().drop_rns_factor(&RNSFactorIndexList::from(
            C_sparse_rns_factor_count..C.base_ring().len(),
            C.base_ring().len(),
        )));
        let sparse_sk = Params::gen_sk(&C_sparse_sk, &mut rng, SecretKeyDistribution::SparseWithHwt(hwt));
        return Self::create(P, C, C_sparse_sk, sparse_sk, standard_sk, rng, noise_sigma);
    }
}

/// Converts a circuit over a BGV plaintext ring into a circuit over the corresponding
/// [`EncodedBGVPlaintextRing`], which allows faster plaintext-ciphertext multiplications.
fn encode_circuit<Inst: BGVInstantiation>(
    circuit: BoundCircuit<PlaintextRing<Inst>>,
    C_master: CiphertextRing<Inst>,
) -> BoundCircuit<EncodedBGVPlaintextRing<Inst>> {
    // `change_ring_unchecked()` would require the new ring before giving up the old one, but
    // here the new ring takes ownership of the old one; hence we go through `into_parts()`
    let (P, galois_group, circuit) = circuit.into_parts();
    let encoded_ring = EncodedBGVPlaintextRingBase::new(P, C_master);
    let circuit = circuit.change_ring_uniform(|x| x.change_ring(|x| encoded_ring.get_ring().rev_delegate(x)));
    BoundCircuit::from_parts(encoded_ring, galois_group, circuit)
}

impl<S: RingStore> BoundDigitExtract<S> {
    /// Evaluates the digit extraction function homomorphically on the given BGV ciphertext.
    ///
    /// `P` must contain the plaintext rings with moduli `p^r, ..., p^e`, over which the
    /// computation is performed. Note that these are in general different from the rings
    /// of the constants of this digit extraction (e.g. if those are `Z/p^iZ`).
    ///
    /// See also [`DigitExtract::evaluate_bgv()`].
    pub fn evaluate_bgv<Inst, Strategy>(
        &self,
        modswitch_strategy: &Strategy,
        P: &[&PlaintextRing<Inst>],
        C_master: &CiphertextRing<Inst>,
        input: ModulusAwareCiphertext<Inst, Strategy>,
        rk: &RelinKey<Inst>,
        gks: &[(GaloisGroupEl, KeySwitchKey<Inst>)],
        debug_sk: Option<&SecretKey<Inst>>,
    ) -> (
        ModulusAwareCiphertext<Inst, Strategy>,
        ModulusAwareCiphertext<Inst, Strategy>,
    )
    where
        Inst: BGVInstantiation,
        Strategy: BGVModswitchStrategy<Inst>,
        S::Type: AsBGVPlaintext<Inst>,
    {
        if let Some(galois_group) = self.galois_group() {
            assert!(
                P.iter()
                    .all(|P| P.acting_galois_group().get_group() == galois_group.get_group())
            );
        }
        self.digit_extract().evaluate_bgv::<_, Inst, Strategy>(
            self.rings(),
            modswitch_strategy,
            P,
            C_master,
            input,
            rk,
            gks,
            debug_sk,
        )
    }
}

impl<R: ?Sized + RingBase> DigitExtract<R> {
    pub fn evaluate_bgv<S, Inst, Strategy>(
        &self,
        rings: &[S],
        modswitch_strategy: &Strategy,
        P: &[&PlaintextRing<Inst>],
        C_master: &CiphertextRing<Inst>,
        input: ModulusAwareCiphertext<Inst, Strategy>,
        rk: &RelinKey<Inst>,
        gks: &[(GaloisGroupEl, KeySwitchKey<Inst>)],
        debug_sk: Option<&SecretKey<Inst>>,
    ) -> (
        ModulusAwareCiphertext<Inst, Strategy>,
        ModulusAwareCiphertext<Inst, Strategy>,
    )
    where
        S: RingStore<Type = R>,
        Inst: BGVInstantiation,
        Strategy: BGVModswitchStrategy<Inst>,
        R: AsBGVPlaintext<Inst>,
    {
        let ZZ = P[0].base_ring().integer_ring();
        let (p, actual_r) = is_prime_power(ZZ, P[0].base_ring().modulus()).unwrap();
        assert!(actual_r >= self.r());
        assert_eq!(self.v() + 1, P.len());
        assert_eq!(self.v() + 1, rings.len());
        assert_el_eq!(ZZbig, self.p(), int_cast(ZZ.clone_el(&p), ZZbig, ZZ));
        for i in 0..=self.v() {
            assert_el_eq!(
                ZZbig,
                ZZbig.pow(ZZbig.clone_el(self.p()), actual_r + i),
                int_cast(ZZ.clone_el(P[i].base_ring().modulus()), ZZbig, ZZ)
            );
        }

        return self.evaluate_generic(
            input,
            |exp, inputs, circuit| {
                let digit_extracted = modswitch_strategy.evaluate_circuit(
                    circuit,
                    &rings[exp - self.r()],
                    P[exp - self.r()],
                    C_master,
                    inputs,
                    Some(rk),
                    gks,
                    debug_sk,
                );
                if circuit.has_multiplication_gates() {
                    if let Some(sk) = debug_sk {
                        println!("Digit extraction modulo p^{} done", exp);
                        for ct in &digit_extracted {
                            modswitch_strategy.print_info(P[exp - self.r()], C_master, ct);
                            let Clocal = Inst::mod_switch_down_C(C_master, &ct.dropped_rns_factor_indices);
                            let sk_local = Inst::mod_switch_sk(&Clocal, C_master, sk);
                            Inst::dec_println_slots(P[exp - self.r()], &Clocal, &ct.data, &sk_local, Some("./cache"));
                            println!();
                        }
                    }
                }
                return digit_extracted;
            },
            |exp_old, exp_new, input| {
                let C_current = Inst::mod_switch_down_C(C_master, &input.dropped_rns_factor_indices);
                let result = ModulusAwareCiphertext {
                    data: Inst::change_plaintext_modulus(
                        P[exp_new - self.r()],
                        P[exp_old - self.r()],
                        &C_current,
                        input.data,
                    ),
                    dropped_rns_factor_indices: input.dropped_rns_factor_indices.clone(),
                    info: input.info,
                };
                return result;
            },
        );
    }
}

#[cfg(test)]
mod test {
    use rand::rngs::StdRng;

    use super::*;
    use crate::bgv::noise_estimator::NaiveBGVNoiseEstimator;

    #[test]
    fn test_digit_extract_homomorphic() {
        feanor_tracing::DelayedLogger::init_test();
        let mut rng = rand::rng();

        let params = Pow2BGV::new(1 << 7);
        let P1 = params.create_plaintext_ring(int_cast(17 * 17, ZZbig, ZZi64));
        let P2 = params.create_plaintext_ring(int_cast(17 * 17 * 17, ZZbig, ZZi64));
        let C_master = params.create_ciphertext_ring(790..800);

        let sk = Pow2BGV::gen_sk(&C_master, &mut rng, SecretKeyDistribution::UniformTernary);
        let rk = Pow2BGV::gen_rk(
            &P2,
            &C_master,
            &mut rng,
            &sk,
            &RNSGadgetVectorDigitIndices::select_digits(7, C_master.base_ring().len()),
            3.2,
        );
        let m = P2.int_hom().map(17 * 17 + 2 * 17 - 3);
        let ct = Pow2BGV::enc_sym(&P2, &C_master, &mut rng, &m, &sk, 3.2);

        let digitextract = BoundDigitExtract::new_digit_retain_based(vec![P1.base_ring(), P2.base_ring()]);
        let strategy = DefaultModswitchStrategy::<_, _, true>::new(NaiveBGVNoiseEstimator);
        let (ct_high, ct_low) = digitextract.evaluate_bgv::<Pow2BGV, _>(
            &strategy,
            &[&P1, &P2],
            &C_master,
            ModulusAwareCiphertext {
                data: ct,
                dropped_rns_factor_indices: RNSFactorIndexList::empty(),
                info: strategy.info_for_fresh_encryption(&P2, &C_master, SecretKeyDistribution::UniformTernary),
            },
            &rk,
            &[],
            Some(&sk),
        );
        let C_result = Pow2BGV::mod_switch_down_C(&C_master, &ct_high.dropped_rns_factor_indices);
        let sk_result = Pow2BGV::mod_switch_sk(&C_result, &C_master, &sk);
        let m_high = Pow2BGV::dec(
            &P1,
            &C_result,
            Pow2BGV::clone_ct(&P1, &C_result, &ct_high.data),
            &sk_result,
        );
        assert!(
            P1.wrt_canonical_basis(&m_high)
                .iter()
                .skip(1)
                .all(|x| P1.base_ring().is_zero(&x))
        );
        let m_high = P1.base_ring().smallest_lift(P1.wrt_canonical_basis(&m_high).at(0));
        assert_eq!(17 + 2, m_high);

        let m_low = Pow2BGV::dec(
            &P2,
            &C_result,
            Pow2BGV::clone_ct(&P2, &C_result, &ct_low.data),
            &sk_result,
        );
        assert!(
            P2.wrt_canonical_basis(&m_low)
                .iter()
                .skip(1)
                .all(|x| P2.base_ring().is_zero(&x))
        );
        let m_low = P2.base_ring().smallest_lift(P2.wrt_canonical_basis(&m_low).at(0));
        assert_eq!(-3, m_low);
    }

    #[test]
    fn test_pow2_bgv_thin_bootstrapping_17() {
        feanor_tracing::DelayedLogger::init_test();
        let mut rng = StdRng::from_seed([0; 32]);

        // 8 slots of rank 16
        let params = Pow2BGV::new(1 << 7);
        let t = int_cast(17, ZZbig, ZZi64);
        let P = params.create_plaintext_ring(t);
        let C_master = params.create_ciphertext_ring(790..800);
        let key_switch_params = RNSGadgetVectorDigitIndices::select_digits(5, C_master.base_ring().len());
        let bootstrapper = ThinBootstrapper::build_pow2(
            &params,
            &P,
            &C_master,
            2,
            None,
            4,
            &key_switch_params,
            DefaultModswitchStrategy::<_, _, true>::new(NaiveBGVNoiseEstimator),
            Some("./cache"),
        );

        let sk = Pow2BGV::gen_sk(&C_master, &mut rng, SecretKeyDistribution::UniformTernary);
        let gk = Pow2BGV::gen_gks(
            bootstrapper.intermediate_plaintext_ring(),
            &C_master,
            &mut rng,
            &sk,
            bootstrapper.required_galois_keys(),
            &key_switch_params,
            3.2,
        );
        let rk = Pow2BGV::gen_rk(
            bootstrapper.intermediate_plaintext_ring(),
            &C_master,
            &mut rng,
            &sk,
            &key_switch_params,
            3.2,
        );

        let m = P.int_hom().map(2);
        let ct = Pow2BGV::enc_sym(&P, &C_master, &mut rng, &m, &sk, 3.2);
        let ct_result = bootstrapper.bootstrap_thin(
            &RNSFactorIndexList::empty(),
            ct,
            &rk,
            &gk,
            SecretKeyDistribution::UniformTernary,
            None,
            Some(&sk),
        );
        let C_result = Pow2BGV::mod_switch_down_C(&C_master, &ct_result.dropped_rns_factor_indices);
        let sk_result = Pow2BGV::mod_switch_sk(&C_result, &C_master, &sk);

        assert_el_eq!(
            P,
            P.int_hom().map(2),
            Pow2BGV::dec(&P, &C_result, ct_result.data, &sk_result)
        );
    }

    #[test]
    fn test_composite_bgv_thin_bootstrapping_2_sparse_key_encapsulation() {
        feanor_tracing::DelayedLogger::init_test();
        let mut rng = StdRng::from_seed([0; 32]);

        // 8 slots of rank 16
        let params = CompositeBGV::new(31, 11);
        let t = int_cast(8, ZZbig, ZZi64);
        let P = params.create_plaintext_ring(t);
        let C_master = params.create_ciphertext_ring(790..800);
        let key_switch_params = RNSGadgetVectorDigitIndices::select_digits(5, C_master.base_ring().len());
        let bootstrapper = ThinBootstrapper::build_odd(
            &params,
            &P,
            &C_master,
            4,
            None,
            4,
            &key_switch_params,
            DefaultModswitchStrategy::<_, _, true>::new(NaiveBGVNoiseEstimator),
            Some("./cache"),
        );

        let sk = CompositeBGV::gen_sk(&C_master, &mut rng, SecretKeyDistribution::UniformTernary);
        let gk = CompositeBGV::gen_gks(
            bootstrapper.intermediate_plaintext_ring(),
            &C_master,
            &mut rng,
            &sk,
            bootstrapper.required_galois_keys(),
            &key_switch_params,
            3.2,
        );
        let rk = CompositeBGV::gen_rk(
            bootstrapper.intermediate_plaintext_ring(),
            &C_master,
            &mut rng,
            &sk,
            &key_switch_params,
            3.2,
        );
        let encaps = SparseKeyEncapsulationKey::new(
            bootstrapper.intermediate_plaintext_ring(),
            &C_master,
            &sk,
            2,
            14,
            &mut rng,
            3.2,
        );

        let m = P.int_hom().map(2);
        let ct = CompositeBGV::enc_sym(&P, &C_master, &mut rng, &m, &sk, 3.2);
        let ct_result = bootstrapper.bootstrap_thin(
            &RNSFactorIndexList::empty(),
            ct,
            &rk,
            &gk,
            SecretKeyDistribution::UniformTernary,
            Some(&encaps),
            Some(&sk),
        );
        let C_result = CompositeBGV::mod_switch_down_C(&C_master, &ct_result.dropped_rns_factor_indices);
        let sk_result = CompositeBGV::mod_switch_sk(&C_result, &C_master, &sk);

        assert_el_eq!(
            P,
            P.int_hom().map(2),
            CompositeBGV::dec(&P, &C_result, ct_result.data, &sk_result)
        );
    }

    #[ignore]
    #[test]
    fn measure_time_single_rns_composite_bgv_thin_bootstrapping() {
        feanor_tracing::DelayedLogger::init_test();

        let mut rng = StdRng::from_seed([0; 32]);

        let t = int_cast(4, ZZbig, ZZi64);
        let sk_distr = SecretKeyDistribution::SparseWithHwt(256);
        let params = CompositeSingleRNSBGV::new(37, 949);
        let P = params.create_plaintext_ring(t);
        let C_master = params.create_ciphertext_ring(805..820);
        assert_eq!(15, C_master.base_ring().len());
        let key_switch_params = RNSGadgetVectorDigitIndices::select_digits(7, C_master.base_ring().len());
        let bootstrapper = ThinBootstrapper::build_odd(
            &params,
            &P,
            &C_master,
            7,
            None,
            4,
            &key_switch_params,
            DefaultModswitchStrategy::<_, _, false>::new(NaiveBGVNoiseEstimator),
            Some("./cache"),
        );

        let sk = CompositeSingleRNSBGV::gen_sk(&C_master, &mut rng, sk_distr);
        let gk = CompositeSingleRNSBGV::gen_gks(
            bootstrapper.intermediate_plaintext_ring(),
            &C_master,
            &mut rng,
            &sk,
            bootstrapper.required_galois_keys(),
            &key_switch_params,
            3.2,
        );
        let rk = CompositeSingleRNSBGV::gen_rk(
            bootstrapper.intermediate_plaintext_ring(),
            &C_master,
            &mut rng,
            &sk,
            &key_switch_params,
            3.2,
        );

        let m = P.int_hom().map(2);
        let ct = CompositeSingleRNSBGV::enc_sym(&P, &C_master, &mut rng, &m, &sk, 3.2);
        let ct_result = bootstrapper.bootstrap_thin(&RNSFactorIndexList::empty(), ct, &rk, &gk, sk_distr, None, None);
        let C_result = CompositeSingleRNSBGV::mod_switch_down_C(&C_master, &ct_result.dropped_rns_factor_indices);
        let sk_result = CompositeSingleRNSBGV::mod_switch_sk(&C_result, &C_master, &sk);
        println!(
            "final noise budget: {}",
            CompositeSingleRNSBGV::noise_budget(&P, &C_result, &ct_result.data, &sk_result)
        );
        let result = CompositeSingleRNSBGV::dec(&P, &C_result, ct_result.data, &sk_result);
        assert_el_eq!(P, P.int_hom().map(2), result);
    }

    #[ignore]
    #[test]
    fn measure_time_double_rns_composite_bgv_thin_bootstrapping() {
        feanor_tracing::DelayedLogger::init_test();

        let mut rng = StdRng::from_seed([0; 32]);

        let t = int_cast(4, ZZbig, ZZi64);
        let sk_distr = SecretKeyDistribution::SparseWithHwt(256);
        let params = CompositeBGV::new(37, 949);
        let P = params.create_plaintext_ring(t);
        let C_master = params.create_ciphertext_ring(805..820);
        assert_eq!(15, C_master.base_ring().len());
        let key_switch_params = RNSGadgetVectorDigitIndices::select_digits(7, C_master.base_ring().len());
        let bootstrapper = ThinBootstrapper::build_odd(
            &params,
            &P,
            &C_master,
            7,
            None,
            4,
            &key_switch_params,
            DefaultModswitchStrategy::<_, _, false>::new(NaiveBGVNoiseEstimator),
            Some("./cache"),
        );

        let sk = CompositeBGV::gen_sk(&C_master, &mut rng, sk_distr);
        let gk = CompositeBGV::gen_gks(
            bootstrapper.intermediate_plaintext_ring(),
            &C_master,
            &mut rng,
            &sk,
            bootstrapper.required_galois_keys(),
            &key_switch_params,
            3.2,
        );
        let rk = CompositeBGV::gen_rk(
            bootstrapper.intermediate_plaintext_ring(),
            &C_master,
            &mut rng,
            &sk,
            &key_switch_params,
            3.2,
        );

        let m = P.int_hom().map(2);
        let ct = CompositeBGV::enc_sym(&P, &C_master, &mut rng, &m, &sk, 3.2);
        let ct_result = bootstrapper.bootstrap_thin(&RNSFactorIndexList::empty(), ct, &rk, &gk, sk_distr, None, None);
        let C_result = CompositeBGV::mod_switch_down_C(&C_master, &ct_result.dropped_rns_factor_indices);
        let sk_result = CompositeBGV::mod_switch_sk(&C_result, &C_master, &sk);
        println!(
            "final noise budget: {}",
            CompositeBGV::noise_budget(&P, &C_result, &ct_result.data, &sk_result)
        );
        let result = CompositeBGV::dec(&P, &C_result, ct_result.data, &sk_result);
        assert_el_eq!(P, P.int_hom().map(2), result);
    }

    #[ignore]
    #[test]
    fn measure_time_double_rns_pow2_bgv_thin_bootstrapping() {
        feanor_tracing::DelayedLogger::init_test();

        let mut rng = StdRng::from_seed([0; 32]);

        let t = int_cast(17, ZZbig, ZZi64);
        let sk_distr = SecretKeyDistribution::SparseWithHwt(256);
        let params = Pow2BGV::new(1 << 16);
        let P = params.create_plaintext_ring(t);
        let C_master = params.create_ciphertext_ring(805..820);
        assert_eq!(15, C_master.base_ring().len());
        let gk_params = RNSGadgetVectorDigitIndices::select_digits(7, C_master.base_ring().len());
        let rk_params = RNSGadgetVectorDigitIndices::select_digits(3, C_master.base_ring().len());
        let bootstrapper = ThinBootstrapper::build_pow2(
            &params,
            &P,
            &C_master,
            2,
            None,
            4,
            &gk_params,
            DefaultModswitchStrategy::<_, _, false>::new(NaiveBGVNoiseEstimator),
            Some("./cache"),
        );

        let sk = Pow2BGV::gen_sk(&C_master, &mut rng, sk_distr);
        let gk = Pow2BGV::gen_gks(
            bootstrapper.intermediate_plaintext_ring(),
            &C_master,
            &mut rng,
            &sk,
            bootstrapper.required_galois_keys(),
            &gk_params,
            3.2,
        );
        let rk = Pow2BGV::gen_rk(
            bootstrapper.intermediate_plaintext_ring(),
            &C_master,
            &mut rng,
            &sk,
            &rk_params,
            3.2,
        );

        let m = P.int_hom().map(2);
        let ct = Pow2BGV::enc_sym(&P, &C_master, &mut rng, &m, &sk, 3.2);
        let ct_result = bootstrapper.bootstrap_thin(&RNSFactorIndexList::empty(), ct, &rk, &gk, sk_distr, None, None);
        let C_result = Pow2BGV::mod_switch_down_C(&C_master, &ct_result.dropped_rns_factor_indices);
        let sk_result = Pow2BGV::mod_switch_sk(&C_result, &C_master, &sk);
        println!(
            "final noise budget: {}",
            Pow2BGV::noise_budget(&P, &C_result, &ct_result.data, &sk_result)
        );
        let result = Pow2BGV::dec(&P, &C_result, ct_result.data, &sk_result);
        assert_el_eq!(P, P.int_hom().map(2), result);
    }
}
