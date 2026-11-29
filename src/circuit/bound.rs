use feanor_math::algorithms::discrete_log::Subgroup;
use feanor_math::group::AbelianGroupStore;
use feanor_math::homomorphism::Homomorphism;
use feanor_math::ring::*;
use feanor_math::rings::zn::ZnRing;
use feanor_math::serialization::SerializableElementRing;
use serde::de::DeserializeSeed;
use serde::{Deserializer, Serialize, Serializer};

use super::evaluator::{CircuitEvaluator, HomEvaluator, HomEvaluatorGal};
use super::serialization::{DeserializeSeedPlaintextCircuit, SerializablePlaintextCircuit};
use super::{CircuitEvaluatorCosts, Coefficient, PlaintextCircuit, create_circuit_cached};
use crate::cache::CachedDataKey;
use crate::number_ring::galois::*;
use crate::number_ring::hypercube::isomorphism::BaseRing;
use crate::number_ring::{NumberRingQuotient, NumberRingQuotientStore};

/// A [`PlaintextCircuit`] together with the ring its constants live in, and
/// (if it contains Galois gates) the Galois group its automorphisms belong to.
///
/// In contrast to [`PlaintextCircuit`], which is a dependent object and requires the ring
/// to be passed to every operation, a [`BoundCircuit`] is self-contained. All operations
/// that combine multiple circuits check that they are defined over the same ring (and the
/// same Galois group), so mixing up rings causes a panic instead of silently producing a
/// wrong circuit.
///
/// # The ring of a circuit
///
/// The ring of a [`BoundCircuit`] is the ring its constants are taken from. The circuit can
/// be evaluated over any ring into which this ring maps, by passing a [`Homomorphism`] to
/// [`BoundCircuit::evaluate_hom()`] (or a custom [`CircuitEvaluator`] to
/// [`BoundCircuit::evaluate_generic()`]). Moving a circuit to a different constant ring is
/// always explicit, either along a homomorphism via [`BoundCircuit::change_ring_hom()`],
/// or via [`BoundCircuit::change_ring_unchecked()`] for maps that are not homomorphisms.
///
/// # The ring store
///
/// `R` is any [`RingStore`], so a [`BoundCircuit`] may own its ring (e.g. `R = RingValue<_>`),
/// borrow it (e.g. `R = &RingValue<_>` or `RingRef<'_, _>`) or share it (e.g. `R = Rc<_>`).
/// [`BoundCircuit::with_ring_store()`] switches between different stores for the same ring.
///
/// # Relationship to [`PlaintextCircuit`]
///
/// [`PlaintextCircuit`] remains the low-level building block, and is what algorithms that
/// construct circuits from many small pieces (e.g. Paterson-Stockmeyer or linear transforms)
/// work with. [`BoundCircuit`] is intended for the boundary, i.e. for circuits that are stored,
/// passed around or evaluated by users. Use [`BoundCircuit::from_parts()`] and
/// [`BoundCircuit::into_parts()`] to convert between the two.
pub struct BoundCircuit<R: RingStore> {
    ring: R,
    galois_group: Option<Subgroup<CyclotomicGaloisGroup>>,
    circuit: PlaintextCircuit<R::Type>,
}

impl<R: RingStore> BoundCircuit<R> {
    /// Creates a [`BoundCircuit`] from a [`PlaintextCircuit`] whose constants live in `ring`,
    /// and whose Galois gates (if any) refer to automorphisms in `galois_group`.
    ///
    /// This is the only place (together with [`BoundCircuit::change_ring_unchecked()`]) where
    /// the caller is responsible for consistency, since this function cannot check that
    /// the constants of `circuit` really are elements of `ring`.
    ///
    /// Panics if the circuit has Galois gates, but no Galois group is given.
    pub fn from_parts(
        ring: R,
        galois_group: Option<Subgroup<CyclotomicGaloisGroup>>,
        circuit: PlaintextCircuit<R::Type>,
    ) -> Self {
        assert!(
            galois_group.is_some() || !circuit.has_galois_gates(),
            "a circuit with Galois gates requires a Galois group"
        );
        Self {
            ring,
            galois_group,
            circuit,
        }
    }

    /// Creates a [`BoundCircuit`] that has no Galois gates, over a ring that does not
    /// necessarily have a Galois action (e.g. `Z` or `Z/nZ`).
    ///
    /// Panics if the circuit has Galois gates.
    pub fn new_no_galois(ring: R, circuit: PlaintextCircuit<R::Type>) -> Self { Self::from_parts(ring, None, circuit) }

    /// Decomposes this [`BoundCircuit`] into its ring, its Galois group and the underlying
    /// dependent [`PlaintextCircuit`].
    pub fn into_parts(self) -> (R, Option<Subgroup<CyclotomicGaloisGroup>>, PlaintextCircuit<R::Type>) {
        (self.ring, self.galois_group, self.circuit)
    }

    /// The ring the constants of this circuit live in.
    pub fn ring(&self) -> &R { &self.ring }

    /// The Galois group that contains the automorphisms used by the Galois gates of this circuit,
    /// if one is known.
    ///
    /// This is always `Some` if the circuit has Galois gates, but may also be `Some` otherwise.
    pub fn galois_group(&self) -> Option<&Subgroup<CyclotomicGaloisGroup>> { self.galois_group.as_ref() }

    /// The underlying dependent [`PlaintextCircuit`], defined over [`BoundCircuit::ring()`].
    pub fn circuit(&self) -> &PlaintextCircuit<R::Type> { &self.circuit }

    /// Asserts that `self` and `other` are defined over the same ring and Galois group, and
    /// returns the parts of `other` that are still relevant.
    fn check_compatible(&self, other: Self) -> (Option<Subgroup<CyclotomicGaloisGroup>>, PlaintextCircuit<R::Type>) {
        assert!(
            self.ring.get_ring() == other.ring.get_ring(),
            "cannot combine circuits over different rings; use `change_ring_hom()` first"
        );
        if let (Some(lhs), Some(rhs)) = (&self.galois_group, &other.galois_group) {
            assert!(
                lhs.get_group() == rhs.get_group(),
                "cannot combine circuits w.r.t. different Galois groups"
            );
        }
        (other.galois_group, other.circuit)
    }

    /// "Concatenates" two circuits, i.e. connects the output wires of `first` to the
    /// inputs of this circuit. See [`PlaintextCircuit::compose()`].
    ///
    /// Panics if the circuits are defined over different rings or Galois groups.
    pub fn compose(self, first: Self) -> Self {
        let (other_galois_group, first) = self.check_compatible(first);
        let circuit = self.circuit.compose(first, &self.ring);
        Self::from_parts(self.ring, self.galois_group.or(other_galois_group), circuit)
    }

    /// "Puts" two circuits "next to each other". See [`PlaintextCircuit::tensor()`].
    ///
    /// Panics if the circuits are defined over different rings or Galois groups.
    pub fn tensor(self, rhs: Self) -> Self {
        let (other_galois_group, rhs) = self.check_compatible(rhs);
        let circuit = self.circuit.tensor(rhs, &self.ring);
        Self::from_parts(self.ring, self.galois_group.or(other_galois_group), circuit)
    }

    /// "Puts" `n` copies of this circuit "next to each other". See
    /// [`PlaintextCircuit::tensor_pow()`].
    pub fn tensor_pow(self, n: usize) -> Self {
        let circuit = self.circuit.tensor_pow(n, &self.ring);
        Self::from_parts(self.ring, self.galois_group, circuit)
    }

    /// Copies all the output wires of this circuit `times` times. See
    /// [`PlaintextCircuit::output_times()`].
    pub fn output_times(self, times: usize) -> Self {
        let circuit = self.circuit.output_times(times, &self.ring);
        Self::from_parts(self.ring, self.galois_group, circuit)
    }

    /// Copies all the output wires of this circuit. See [`PlaintextCircuit::output_twice()`].
    pub fn output_twice(self) -> Self { self.output_times(2) }

    /// Replaces the ring store by another store for the same ring. Use this to switch e.g.
    /// from a borrowed to an owned or shared ring.
    ///
    /// Panics if `new_ring` is not the same ring as [`BoundCircuit::ring()`].
    pub fn with_ring_store<S: RingStore<Type = R::Type>>(self, new_ring: S) -> BoundCircuit<S> {
        assert!(self.ring.get_ring() == new_ring.get_ring());
        BoundCircuit {
            ring: new_ring,
            galois_group: self.galois_group,
            circuit: self.circuit,
        }
    }

    /// Maps all constants of this circuit along the given homomorphism, giving a circuit
    /// over its codomain `new_ring`. The Galois group is kept as is.
    ///
    /// Panics if the domain of `hom` is not [`BoundCircuit::ring()`], or its codomain is not
    /// `new_ring`.
    pub fn change_ring_hom<S, H>(self, new_ring: S, hom: H) -> BoundCircuit<S>
    where
        S: RingStore,
        H: Homomorphism<R::Type, S::Type>,
    {
        assert!(hom.domain().get_ring() == self.ring.get_ring());
        assert!(hom.codomain().get_ring() == new_ring.get_ring());
        let circuit = self.circuit.change_ring_uniform(|c| match c {
            Coefficient::Zero => Coefficient::Zero,
            Coefficient::One => Coefficient::One,
            Coefficient::NegOne => Coefficient::NegOne,
            Coefficient::Integer(x) => Coefficient::Integer(x),
            Coefficient::Other(x) => Coefficient::from(hom.map(x), &new_ring),
        });
        BoundCircuit::from_parts(new_ring, self.galois_group, circuit)
    }

    /// Maps all constants of this circuit using the given function, giving a circuit over
    /// `new_ring`. The Galois group is kept as is.
    ///
    /// In contrast to [`BoundCircuit::change_ring_hom()`], this cannot check that `f` is
    /// compatible with the rings, so the caller is responsible for the result making sense.
    /// Prefer [`BoundCircuit::change_ring_hom()`] whenever the map is a homomorphism.
    pub fn change_ring_unchecked<S, F>(self, new_ring: S, f: F) -> BoundCircuit<S>
    where
        S: RingStore,
        F: FnMut(Coefficient<R::Type>) -> Coefficient<S::Type>,
    {
        let circuit = self.circuit.change_ring_uniform(f);
        BoundCircuit::from_parts(new_ring, self.galois_group, circuit)
    }

    /// Evaluates the circuit on inputs of type `T` using the given [`CircuitEvaluator`].
    ///
    /// Since the evaluator is arbitrary, this cannot check that it is compatible
    /// with [`BoundCircuit::ring()`].
    pub fn evaluate_generic<'a, T, E>(&'a self, inputs: &[T], evaluator: E) -> Vec<T>
    where
        E: CircuitEvaluator<'a, T, R::Type>,
    {
        self.circuit.evaluate_generic(inputs, evaluator)
    }

    /// Evaluates the circuit over its own ring.
    ///
    /// Panics if the circuit contains Galois gates.
    pub fn evaluate_no_galois(&self, inputs: &[El<R>]) -> Vec<El<R>> {
        self.circuit.evaluate_no_galois(inputs, self.ring.identity())
    }

    /// Evaluates the circuit over the codomain of `hom`, which must have the ring of this
    /// circuit as domain.
    ///
    /// Panics if the circuit contains Galois gates, or the domain of `hom` is not
    /// [`BoundCircuit::ring()`].
    pub fn evaluate_hom_no_galois<S, H>(&self, inputs: &[S::Element], hom: H) -> Vec<S::Element>
    where
        S: ?Sized + RingBase,
        H: Homomorphism<R::Type, S>,
    {
        assert!(hom.domain().get_ring() == self.ring.get_ring());
        self.circuit.evaluate_generic(inputs, HomEvaluator::new(hom))
    }

    /// Evaluates the circuit over the codomain of `hom`, which must have the ring of this
    /// circuit as domain.
    ///
    /// Panics if the domain of `hom` is not [`BoundCircuit::ring()`], or if the Galois group
    /// acting on the codomain of `hom` is not the Galois group of this circuit.
    pub fn evaluate_hom<S, H>(&self, inputs: &[S::Element], hom: H) -> Vec<S::Element>
    where
        S: ?Sized + RingBase + NumberRingQuotient,
        H: Homomorphism<R::Type, S>,
    {
        assert!(hom.domain().get_ring() == self.ring.get_ring());
        if let Some(galois_group) = &self.galois_group {
            assert!(galois_group.get_group() == hom.codomain().acting_galois_group().get_group());
        }
        self.circuit.evaluate_generic(inputs, HomEvaluatorGal::new(hom))
    }

    /// Returns the Galois automorphisms for which Galois keys are required to evaluate this
    /// circuit homomorphically.
    pub fn required_galois_keys(&self) -> Vec<GaloisGroupEl> {
        match &self.galois_group {
            Some(galois_group) => self.circuit.required_galois_keys(galois_group),
            None => {
                debug_assert!(!self.circuit.has_galois_gates());
                Vec::new()
            }
        }
    }

    pub fn input_count(&self) -> usize { self.circuit.input_count() }

    pub fn output_count(&self) -> usize { self.circuit.output_count() }

    pub fn has_galois_gates(&self) -> bool { self.circuit.has_galois_gates() }

    pub fn has_multiplication_gates(&self) -> bool { self.circuit.has_multiplication_gates() }

    pub fn is_linear(&self) -> bool { self.circuit.is_linear() }

    pub fn mul_depth(&self, i: usize) -> usize { self.circuit.mul_depth(i) }

    pub fn total_mul_depth(&self, i: usize) -> usize { self.circuit.total_mul_depth(i) }

    pub fn max_mul_depth(&self) -> usize { self.circuit.max_mul_depth() }

    pub fn cost(&self, costs: &CircuitEvaluatorCosts) -> f64 { self.circuit.cost(costs) }
}

/// Elementary circuits.
///
/// These mirror the corresponding constructors of [`PlaintextCircuit`], but take ownership
/// of the ring store. None of them contains Galois gates, except for [`BoundCircuit::gal()`]
/// and [`BoundCircuit::gal_many()`].
impl<R: RingStore> BoundCircuit<R> {
    /// See [`PlaintextCircuit::identity()`].
    pub fn identity(wire_count: usize, ring: R) -> Self {
        let circuit = PlaintextCircuit::identity(wire_count, &ring);
        Self::new_no_galois(ring, circuit)
    }

    /// See [`PlaintextCircuit::drop()`].
    pub fn drop(wire_count: usize, ring: R) -> Self { Self::new_no_galois(ring, PlaintextCircuit::drop(wire_count)) }

    /// See [`PlaintextCircuit::select()`].
    pub fn select(input_wire_count: usize, output_wires: &[usize], ring: R) -> Self {
        let circuit = PlaintextCircuit::select(input_wire_count, output_wires, &ring);
        Self::new_no_galois(ring, circuit)
    }

    /// See [`PlaintextCircuit::add()`].
    pub fn add(ring: R) -> Self {
        let circuit = PlaintextCircuit::add(&ring);
        Self::new_no_galois(ring, circuit)
    }

    /// See [`PlaintextCircuit::sub()`].
    pub fn sub(ring: R) -> Self {
        let circuit = PlaintextCircuit::sub(&ring);
        Self::new_no_galois(ring, circuit)
    }

    /// See [`PlaintextCircuit::mul()`].
    pub fn mul(ring: R) -> Self {
        let circuit = PlaintextCircuit::mul(&ring);
        Self::new_no_galois(ring, circuit)
    }

    /// See [`PlaintextCircuit::square()`].
    pub fn square(ring: R) -> Self {
        let circuit = PlaintextCircuit::square(&ring);
        Self::new_no_galois(ring, circuit)
    }

    /// See [`PlaintextCircuit::constant()`].
    pub fn constant(el: El<R>, ring: R) -> Self {
        let circuit = PlaintextCircuit::constant(el, &ring);
        Self::new_no_galois(ring, circuit)
    }

    /// See [`PlaintextCircuit::linear_transform_ring()`].
    pub fn linear_transform(coeffs: &[El<R>], ring: R) -> Self {
        let circuit = PlaintextCircuit::linear_transform_ring(coeffs, &ring);
        Self::new_no_galois(ring, circuit)
    }

    /// See [`PlaintextCircuit::gal()`].
    pub fn gal(g: GaloisGroupEl, galois_group: Subgroup<CyclotomicGaloisGroup>, ring: R) -> Self {
        Self::gal_many(std::slice::from_ref(&g), galois_group, ring)
    }

    /// See [`PlaintextCircuit::gal_many()`].
    pub fn gal_many(gs: &[GaloisGroupEl], galois_group: Subgroup<CyclotomicGaloisGroup>, ring: R) -> Self {
        let circuit = PlaintextCircuit::gal_many(gs, &galois_group, &ring);
        Self::from_parts(ring, Some(galois_group), circuit)
    }
}

impl<R> BoundCircuit<R>
where
    R: RingStore,
    R::Type: NumberRingQuotient,
{
    /// Creates a [`BoundCircuit`] over a ring with a Galois action, using the Galois group
    /// acting on `ring` for the Galois gates of the circuit.
    pub fn new(ring: R, circuit: PlaintextCircuit<R::Type>) -> Self {
        let galois_group = ring.acting_galois_group().clone();
        Self::from_parts(ring, Some(galois_group), circuit)
    }

    /// Evaluates the circuit over its own ring.
    pub fn evaluate(&self, inputs: &[El<R>]) -> Vec<El<R>> { self.evaluate_hom(inputs, self.ring.identity()) }

    /// Like [`create_circuit_cached()`], but returns a [`BoundCircuit`] over `ring`.
    pub fn create_cached<F>(ring: R, keys: &[CachedDataKey], cache_dir: Option<&str>, create: F) -> Self
    where
        R::Type: SerializableElementRing,
        BaseRing<R>: ZnRing,
        F: FnOnce() -> PlaintextCircuit<R::Type>,
    {
        let circuit = create_circuit_cached(&ring, keys, cache_dir, create);
        Self::new(ring, circuit)
    }
}

impl<R: RingStore + Clone> Clone for BoundCircuit<R> {
    fn clone(&self) -> Self {
        Self {
            ring: self.ring.clone(),
            galois_group: self.galois_group.clone(),
            circuit: self.circuit.clone(&self.ring),
        }
    }
}

impl<R: RingStore> PartialEq for BoundCircuit<R> {
    fn eq(&self, other: &Self) -> bool {
        self.ring.get_ring() == other.ring.get_ring()
            && self.galois_group.as_ref().map(|g| g.get_group()) == other.galois_group.as_ref().map(|g| g.get_group())
            && self.circuit.eq(&other.circuit, &self.ring, self.galois_group.as_ref())
    }
}

/// Serializes only the circuit, not the ring or the Galois group. To deserialize,
/// use [`DeserializeSeedBoundCircuit`], which takes them as seed.
impl<R> Serialize for BoundCircuit<R>
where
    R: RingStore,
    R::Type: SerializableElementRing,
{
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        SerializablePlaintextCircuit {
            circuit: &self.circuit,
            ring: &self.ring,
            galois_group: self.galois_group.as_ref(),
        }
        .serialize(serializer)
    }
}

/// [`DeserializeSeed`] for a [`BoundCircuit`], which is given the ring and Galois group
/// of the circuit, and produces a [`BoundCircuit`] that owns them.
pub struct DeserializeSeedBoundCircuit<R: RingStore> {
    pub ring: R,
    pub galois_group: Option<Subgroup<CyclotomicGaloisGroup>>,
}

impl<'de, R> DeserializeSeed<'de> for DeserializeSeedBoundCircuit<R>
where
    R: RingStore,
    R::Type: SerializableElementRing,
{
    type Value = BoundCircuit<R>;

    fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        let circuit = DeserializeSeedPlaintextCircuit {
            ring: &self.ring,
            galois_group: self.galois_group.as_ref(),
        }
        .deserialize(deserializer)?;
        Ok(BoundCircuit::from_parts(self.ring, self.galois_group, circuit))
    }
}

#[cfg(test)]
mod test {
    use feanor_math::assert_el_eq;
    use feanor_math::rings::extension::FreeAlgebraStore;
    use feanor_math::rings::zn::zn_64::Zn;

    use super::*;
    use crate::ZZi64;
    use crate::number_ring::pow2_cyclotomic::Pow2CyclotomicNumberRing;
    use crate::number_ring::quotient_by_int::NumberRingQuotientByIntBase;

    #[test]
    fn test_bound_circuit_compose_evaluate() {
        let ring = ZZi64;
        // x -> x^2 + 3 x
        let x_sqr = BoundCircuit::square(ring);
        let lin = BoundCircuit::linear_transform(&[1, 3], ring);
        let circuit = lin.compose(
            x_sqr
                .tensor(BoundCircuit::identity(1, ring))
                .compose(BoundCircuit::identity(1, ring).output_twice()),
        );
        assert_eq!(vec![4 + 6], circuit.evaluate_no_galois(&[2]));

        // evaluate along the homomorphism `Z -> Z/7Z`
        let Fp = Zn::new(7);
        let result = circuit.evaluate_hom_no_galois(&[Fp.int_hom().map(5)], Fp.can_hom(&ZZi64).unwrap());
        assert_el_eq!(Fp, Fp.int_hom().map(25 + 15), &result[0]);
    }

    #[test]
    fn test_bound_circuit_change_ring_hom() {
        let Fp = Zn::new(7);
        let circuit = BoundCircuit::linear_transform(&[3, 5], ZZi64).change_ring_hom(Fp, Fp.can_hom(&ZZi64).unwrap());
        let result = circuit.evaluate_no_galois(&[Fp.int_hom().map(1), Fp.int_hom().map(1)]);
        assert_el_eq!(Fp, Fp.int_hom().map(8), &result[0]);
    }

    #[test]
    #[should_panic(expected = "cannot combine circuits over different rings")]
    fn test_bound_circuit_compose_different_rings() {
        let Z7 = Zn::new(7);
        let Z11 = Zn::new(11);
        let _ = BoundCircuit::add(Z7).compose(BoundCircuit::identity(2, Z11));
    }

    #[test]
    fn test_bound_circuit_galois() {
        let ring = NumberRingQuotientByIntBase::new(Pow2CyclotomicNumberRing::new(16), Zn::new(17));
        let galois_group = ring.acting_galois_group().clone();
        let g = galois_group.from_representative(3);
        let circuit = BoundCircuit::add(&ring)
            .compose(BoundCircuit::gal(g, galois_group, &ring).tensor(BoundCircuit::identity(1, &ring)))
            .compose(BoundCircuit::identity(1, &ring).output_twice());
        assert!(circuit.galois_group().is_some());
        assert_eq!(1, circuit.required_galois_keys().len());

        let x = ring.canonical_gen();
        let result = circuit.evaluate(&[ring.clone_el(&x)]);
        assert_el_eq!(&ring, ring.add(ring.pow(ring.clone_el(&x), 3), x), &result[0]);
    }
}
