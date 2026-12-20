# The smooth locus

For a ring map $R\to A$, start at a prime of $A$: the pointwise condition uses formal smoothness of the local ring over $R$. If $A$ is finitely presented over $R$, those points form an open set, and a smooth principal neighborhood can be found around each one. The plane-curve tests below give concrete ways to identify such points.

## The pointwise condition

- [Smoothness at a prime via the local ring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Locus.lean#L45 "Algebra.IsSmoothAt")
- [The smooth locus of an algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Locus.lean#L50 "Algebra.smoothLocus")
- [Restricting the smooth locus to a principal localization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Locus.lean#L110 "Algebra.smoothLocus_comap_of_isLocalization")

## Tests for finitely presented algebras

- [A principal open lies in the smooth locus exactly when its algebra is smooth](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Locus.lean#L92 "Algebra.basicOpen_subset_smoothLocus_iff_smooth")
- [A smooth prime has a smooth principal neighborhood](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Locus.lean#L149 "Algebra.IsSmoothAt.exists_notMem_smooth")
- [The smooth locus of a finitely presented algebra is open](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Locus.lean#L123 "Algebra.isOpen_smoothLocus")
- [Formal smoothness detected at all primes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Locus.lean#L99 "Algebra.smoothLocus_eq_univ_iff")

## Plane curves

- [A plane curve is smooth where a partial derivative is a unit](is-smooth-at-plane-curve-of-pderiv-not-m.md)
- [A plane curve is not smooth where both partial derivatives vanish](eval-pderiv-ne-zero-or-of-is-smooth-at.md)
- [The converse of the Jacobian criterion for a plane curve over a ring](pderiv-not-mem-or-of-is-smooth-at.md)

## Hypersurfaces

- [Regularity of a hypersurface from higher differentials](regularity-of-a-hypersurface-from-higher-differentials.md)

## Related results

- [Smoothness at a prime from smoothness of a basic open](../smooth-and-formally-smooth-algebras/is-smooth-at-of-formally-smooth-localiza.md)
