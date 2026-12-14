# Center of the general linear group and its action on lines

Let $F$ be a field, $n\ge 2$, and $A\in\mathrm{GL}_n(F)$. The following are equivalent: $A$ lies in the center of $\mathrm{GL}_n(F)$; $A$ preserves every one-dimensional subspace of $F^n$; and $A=\lambda I_n$ for some nonzero $\lambda\in F$, where $I_n$ is the identity matrix.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Center of a group](../../../group-basics/group-center.md)
- [Projective space of a vector space over a division ring](../../../../Geometry/affine-and-projective-geometry/projective-spaces-and-incidence/projective-space-of-a-vector-space.md)

## Proof depends on

- [Elementary transvection](../../double-commutators-of-transvections/is-elementary-transvection.md)

## Remarks

[`Matrix.GeneralLinearGroup.center_eq_range_scalar`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Basic.lean#L52 "Matrix.GeneralLinearGroup.center_eq_range_scalar") identifies the center with the invertible scalars over any commutative ring. It does not state the projective-action criterion.

## Sources

- Peter J. Cameron, [*Notes on finite group theory*](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013, §2.3.2, Proposition 2.3.5, pp. 58–59.
