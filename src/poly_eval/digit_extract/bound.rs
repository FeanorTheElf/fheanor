use std::ops::Deref;

use feanor_math::algorithms::discrete_log::Subgroup;
use feanor_math::assert_el_eq;
use feanor_math::group::AbelianGroupStore;
use feanor_math::integer::*;
use feanor_math::ring::*;
use feanor_math::serialization::SerializableElementRing;

use super::DigitExtract;
use crate::number_ring::galois::*;
use crate::number_ring::hypercube::isomorphism::HypercubeIsomorphism;
use crate::number_ring::{NumberRingQuotient, NumberRingQuotientStore};
use crate::{NiceZn, ZZbig};

/// A [`DigitExtract`] together with the rings `Z/p^rZ, ..., Z/p^eZ` (or `R/p^rR, ..., R/p^eR`)
/// its constants live in, and the Galois group its Galois gates (if any) refer to.
///
/// In contrast to [`DigitExtract`], which is a dependent object, a [`BoundDigitExtract`] is
/// self-contained, so functions like [`BoundDigitExtract::evaluate_plain()`] don't require
/// the sequence of rings as parameter. In particular, `p`, `r`, `v` and `e` are derived
/// from the stored rings, and checked once during construction.
///
/// See also [`crate::circuit::bound::BoundCircuit`], which follows the same design.
pub struct BoundDigitExtract<S: RingStore> {
    /// `rings[i]` is the ring of the constants used modulo `p^(r + i)`
    rings: Vec<S>,
    galois_group: Option<Subgroup<CyclotomicGaloisGroup>>,
    digit_extract: DigitExtract<S::Type>,
}

impl<S: RingStore> BoundDigitExtract<S> {
    fn check_p_r_v_e(digit_extract: &DigitExtract<S::Type>, p: El<BigIntRing>, r: usize, v: usize, e: usize) {
        assert_el_eq!(ZZbig, p, digit_extract.p());
        assert_eq!(r, digit_extract.r(), "rings[0] must be the ring modulo p^r");
        assert_eq!(
            v,
            digit_extract.v(),
            "there must be a ring for every modulus p^r, ..., p^e"
        );
        assert_eq!(e, digit_extract.e());
    }

    /// Decomposes this object into its rings, its Galois group and the underlying dependent
    /// [`DigitExtract`].
    pub fn into_parts(self) -> (Vec<S>, Option<Subgroup<CyclotomicGaloisGroup>>, DigitExtract<S::Type>) {
        (self.rings, self.galois_group, self.digit_extract)
    }

    /// The rings `Z/p^rZ, ..., Z/p^eZ` (or the corresponding extension rings) the constants
    /// of this digit extraction live in.
    pub fn rings(&self) -> &[S] { &self.rings }

    /// The Galois group the Galois gates of the digit extraction circuits refer to, if any.
    pub fn galois_group(&self) -> Option<&Subgroup<CyclotomicGaloisGroup>> { self.galois_group.as_ref() }

    /// The underlying dependent [`DigitExtract`], defined over [`BoundDigitExtract::rings()`].
    pub fn digit_extract(&self) -> &DigitExtract<S::Type> { &self.digit_extract }

    /// Returns `r`, i.e. the number of base-`p` digits in the final output.
    pub fn r(&self) -> usize { self.digit_extract.r() }

    /// Returns `e`, i.e. the number of base-`p` digits in the input.
    pub fn e(&self) -> usize { self.digit_extract.e() }

    /// Returns `v`, i.e. the number of base-`p` digits that are removed during digit extraction.
    pub fn v(&self) -> usize { self.digit_extract.v() }

    pub fn p(&self) -> &El<BigIntRing> { self.digit_extract.p() }

    /// Returns the ring of the constants used modulo `p^exp`, for `r <= exp <= e`.
    pub fn ring_for_exponent(&self, exp: usize) -> &S {
        assert!(self.r() <= exp && exp <= self.e());
        &self.rings[exp - self.r()]
    }

    /// Returns the Galois automorphisms for which Galois keys are required to evaluate this
    /// digit extraction homomorphically.
    pub fn required_galois_keys(&self) -> Vec<GaloisGroupEl> {
        match &self.galois_group {
            Some(galois_group) => self.digit_extract.required_galois_keys(galois_group),
            None => Vec::new(),
        }
    }

    /// Returns `true` if `self` and `other` are defined over the same rings.
    pub fn same_rings(&self, other: &Self) -> bool {
        self.rings.len() == other.rings.len()
            && self
                .rings
                .iter()
                .zip(other.rings.iter())
                .all(|(lhs, rhs)| lhs.get_ring() == rhs.get_ring())
    }

    fn assert_no_galois_gates(digit_extract: &DigitExtract<S::Type>) {
        assert!(
            digit_extract
                .extraction_circuits
                .iter()
                .all(|c| !c.circuit.has_galois_gates()),
            "digit extraction circuits with Galois gates require a Galois group"
        );
    }
}

impl<S> BoundDigitExtract<S>
where
    S: RingStore,
    S::Type: NiceZn,
{
    /// Creates a [`BoundDigitExtract`] over the scalar rings `Z/p^rZ, ..., Z/p^eZ`.
    ///
    /// Panics if `rings` does not match `p`, `r`, `v` and `e` of `digit_extract`, or if
    /// the digit extraction circuits contain Galois gates.
    pub fn from_parts_zn(rings: Vec<S>, digit_extract: DigitExtract<S::Type>) -> Self {
        let (p, r, v, e) = DigitExtract::get_p_r_v_e(rings.iter());
        Self::check_p_r_v_e(&digit_extract, p, r, v, e);
        Self::assert_no_galois_gates(&digit_extract);
        Self {
            rings,
            galois_group: None,
            digit_extract,
        }
    }

    /// See [`DigitExtract::new_digit_retain_based()`].
    pub fn new_digit_retain_based(rings: Vec<S>) -> Self {
        let digit_extract = DigitExtract::new_digit_retain_based(&rings);
        Self::from_parts_zn(rings, digit_extract)
    }

    /// See [`DigitExtract::new_bounded_error()`].
    pub fn new_bounded_error(rings: Vec<S>, B: i64) -> Self {
        let digit_extract = DigitExtract::new_bounded_error(&rings, B);
        Self::from_parts_zn(rings, digit_extract)
    }

    /// See [`DigitExtract::new_precomputed_p_is_2()`].
    pub fn new_precomputed_p_is_2(rings: Vec<S>) -> Self {
        let digit_extract = DigitExtract::new_precomputed_p_is_2(&rings);
        Self::from_parts_zn(rings, digit_extract)
    }

    /// Computes the digit extraction function on the given input, which must be an
    /// element of `Z/p^eZ`, i.e. of the last ring in [`BoundDigitExtract::rings()`].
    ///
    /// See [`DigitExtract::evaluate_plain()`] for details.
    pub fn evaluate_plain(&self, input: El<S>) -> (El<S>, El<S>) {
        self.digit_extract.evaluate_plain(input, &self.rings)
    }

    /// Maps the constants of this digit extraction into the plaintext rings `R/p^rR, ...,
    /// R/p^eR`, whose base rings must be the rings of this object.
    ///
    /// See [`DigitExtract::embed_plaintext_ring()`].
    pub fn embed_plaintext_ring<T>(self, new_rings: Vec<T>) -> BoundDigitExtract<T>
    where
        T: RingStore,
        T::Type: NumberRingQuotient,
        <T::Type as RingExtension>::BaseRing: RingStore<Type = S::Type>,
    {
        assert_eq!(self.rings.len(), new_rings.len());
        for (old, new) in self.rings.iter().zip(new_rings.iter()) {
            assert!(old.get_ring() == new.base_ring().get_ring());
        }
        let digit_extract = self.digit_extract.embed_plaintext_ring(&new_rings);
        BoundDigitExtract::from_parts(new_rings, digit_extract)
    }
}

impl<S> BoundDigitExtract<S>
where
    S: RingStore,
    S::Type: NumberRingQuotient,
    <<S::Type as RingExtension>::BaseRing as RingStore>::Type: NiceZn,
{
    /// Creates a [`BoundDigitExtract`] over the plaintext rings `R/p^rR, ..., R/p^eR`, using
    /// the Galois group acting on them for Galois gates.
    ///
    /// Panics if `rings` does not match `p`, `r`, `v` and `e` of `digit_extract`, or if
    /// the rings are not all quotients of the same number ring.
    pub fn from_parts(rings: Vec<S>, digit_extract: DigitExtract<S::Type>) -> Self {
        let (p, r, v, e) = DigitExtract::get_p_r_v_e(rings.iter().map(|ring| ring.base_ring()));
        Self::check_p_r_v_e(&digit_extract, p, r, v, e);
        for ring in &rings {
            assert!(ring.number_ring() == rings[0].number_ring());
            assert!(ring.acting_galois_group().get_group() == rings[0].acting_galois_group().get_group());
        }
        let galois_group = rings[0].acting_galois_group().clone();
        Self {
            rings,
            galois_group: Some(galois_group),
            digit_extract,
        }
    }

    /// See [`DigitExtract::new_default()`].
    pub fn new_default<C, S2>(rings: Vec<S>, hypercube_iso: &C, B: Option<i64>, cache_dir: Option<&str>) -> Self
    where
        C: Deref<Target = HypercubeIsomorphism<S2>>,
        S2: RingStore<Type = S::Type>,
        S::Type: SerializableElementRing,
    {
        let ring_refs = rings.iter().collect::<Vec<_>>();
        let digit_extract = DigitExtract::new_default(&ring_refs, hypercube_iso, B, cache_dir);
        Self::from_parts(rings, digit_extract)
    }
}

#[cfg(test)]
mod test {
    use feanor_math::homomorphism::Homomorphism;
    use feanor_math::rings::zn::zn_big;

    use super::*;

    fn rings(p: i64, exps: std::ops::RangeInclusive<usize>) -> Vec<zn_big::Zn<BigIntRing>> {
        exps.map(|k| zn_big::Zn::new(ZZbig, ZZbig.pow(int_cast(p, ZZbig, crate::ZZi64), k)))
            .collect()
    }

    #[test]
    fn test_bound_digit_extract_evaluate_plain() {
        // p = 7, r = 1, e = 3
        let digit_extract = BoundDigitExtract::new_digit_retain_based(rings(7, 1..=3));
        assert_eq!(1, digit_extract.r());
        assert_eq!(2, digit_extract.v());
        assert_eq!(3, digit_extract.e());

        let x = 2 * 49 + 3 * 7 - 1;
        let Zpe = digit_extract.ring_for_exponent(3);
        let (high, low) = digit_extract.evaluate_plain(Zpe.int_hom().map(x));
        assert_el_eq!(
            digit_extract.ring_for_exponent(1),
            digit_extract.ring_for_exponent(1).int_hom().map(2),
            high
        );
        assert_el_eq!(Zpe, Zpe.int_hom().map(3 * 7 - 1), low);
    }

    #[test]
    #[should_panic(expected = "rings[0] must be the ring modulo p^r")]
    fn test_bound_digit_extract_wrong_rings() {
        let digit_extract = DigitExtract::new_digit_retain_based(&rings(7, 1..=3));
        let _ = BoundDigitExtract::from_parts_zn(rings(7, 2..=3), digit_extract);
    }
}
