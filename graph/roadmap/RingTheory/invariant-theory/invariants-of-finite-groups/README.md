# Invariants of finite groups acting on commutative rings

The fixed subring records the elements unchanged by every symmetry. Products over the group give integral equations over that subring; sums over cosets give relative traces.

- [The fixed subring of a group action](fixed-subring.md)
- [The fixed subring of a degree-preserving action is graded](grading-of-the-fixed-subring.md)
- [Separating sets and fixed subspaces](separating-sets-and-fixed-subspaces/README.md)
- [Polynomial geometric separating algebras](polynomial-geometric-separating-algebras/README.md)
- [The polynomial of the translates of a ring element](polynomial-of-translates.md)
- [Fixed-vector degrees for cyclic p-groups](fixed-vector-degrees-for-cyclic-p-groups/README.md)
- [The coefficients of the polynomial of translates are invariant](fixed-coefficients.md)
- [A ring is integral over the fixed subring of a finite group](integral-over-invariants.md)
- [SAGBI bases for invariant Laurent polynomials](sagbi-bases-for-invariant-laurent-polynomials/README.md)
- [The product of all translates lies in the fixed subring](invariance-of-the-group-norm.md)
- [Minimum separating sets over finite fields](minimum-separating-sets-over-finite-fields/README.md)
- [The relative trace has ideal image in the fixed subring](relative-trace.md)
- [Separating fixed vectors from zero](separating-fixed-vectors-from-zero/README.md)
- [The transfer quotient for a cyclic group of prime order](transfer-quotient-for-cyclic-groups-of-prime-order.md)
- [An invariant polynomial lifts a power of a linear factor](lift-a-power-of-a-linear-factor.md)
- [Orbit polynomial coefficients for an element of an extended ideal](orbit-coefficients-in-an-extended-ideal.md)
- [Expansion of multisymmetric separating sets](expansion-of-multisymmetric-separating-sets/README.md)

## Related results

- For a compact totally disconnected group acting continuously by algebra automorphisms on a discrete commutative algebra whose fixed elements are the image of its base: [Integrality for a continuous profinite action](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Invariant/Profinite.lean#L48 "Algebra.IsInvariant.isIntegral_of_profinite"), and [Conjugacy of primes with equal contraction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Invariant/Profinite.lean#L60 "Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite").
- For the coset sum viewed as a map in group cohomology: [Corestriction in degree zero is the norm](../../../RepresentationTheory/group-cohomology/cor-zero-apply.md).
- Conjugacy of the primes above a prime of $A^G$: [Primes with the same contraction to an invariant ring are conjugate](../invariant-point-maps/exists-smul-eq-of-under-eq.md).
- Finite generation of the invariants of a finite group acting by $k$-algebra automorphisms on a finitely generated algebra over a field $k$: [Finiteness over a subring containing the invariants](../module-finite-and-finite-type-of-finite.md).
- Localization at a multiplicative set in $A^G$: [Fixed elements commute with localization](../invariant-localization/is-localization-of-mem-range-iff.md).

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Exercise (10.22), p. 63, and Theorem (16.22), p. 99 (finite generation over a Noetherian base).
- The Stacks Project, revision 58aa526, More on Algebra, Lemma 15.112.8, <https://stacks.math.columbia.edu/tag/0BRI> (primes), and Lemmas 15.112.7–8 and proof of Lemma 15.112.9, <https://stacks.math.columbia.edu/tag/0BRH> and <https://stacks.math.columbia.edu/tag/0BRJ> (flat base change and localization).
