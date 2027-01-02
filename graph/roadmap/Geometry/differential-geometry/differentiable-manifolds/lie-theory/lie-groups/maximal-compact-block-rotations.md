# Block rotations in the identity component of an orthogonal group

Let $p,q\ge1$ be integers. Write $G=\mathrm{SO}_0(p,q)$ for the identity component of the determinant-one real matrices preserving the form with matrix $\operatorname{diag}(I_p,-I_q)$. The stabilizer in $G$ of the first coordinate $p$-plane is

$$K=\{\operatorname{diag}(A,B):A\in\mathrm{SO}(p),\ B\in\mathrm{SO}(q)\}.$$

This is a maximal compact subgroup of $G$: it is compact and no compact subgroup of $G$ strictly contains it.

## Depends on

- [Lie group](lie-group/lie-group.md)
- [Subgroup](../../../../../GroupTheory/group-basics/subgroup.md)
- [Compact space](../../../../../Topology/topological-spaces/compact-space.md)
- [Connected component of a point](../../../../../Topology/general-topology/connectedness/connected-component.md): the component containing the identity matrix.
- [Stabilizer of a point under a group action](../../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md): the action on $p$-planes.
- [Special orthogonal group of matrices](../../../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/special-orthogonal-group.md): the two real block groups.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Zero determinant and nonzero solutions of a homogeneous system](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/zero-determinant-and-nonzero-solutions.md): nonsingularity of both diagonal blocks.
- [Connected sets](../../../../../Topology/general-topology/connectedness/connected-sets/connected-sets.md): constancy of the signs of the two determinants.
- [Determinant of a matrix product](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/det-mul.md)
- [Connectedness of a closed interval](../../../../../Topology/general-topology/connectedness/is-connected-icc.md): the parameter interval for paths of plane rotations.
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md): normalization of a pair of coordinates.
- [Compactness of the real special orthogonal group](../../../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/is-compact-special-orthogonal-group.md)
- [Tychonoff's theorem](../../../../../Topology/compactness/tychonoff-theorem.md): compactness of the product of the two block groups.
- [The image of a compact subset under a map continuous on it](../../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md): the block diagonal embedding.
- [Polar decomposition of invertible real matrices](../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/polar-decomposition/polar-decomposition-theorem/polar-decomposition-gl-real.md): existence and uniqueness of the orthogonal and positive factors.
- [Positive definite matrix](../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Spectral theorem for Hermitian matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): an orthonormal eigenbasis for the positive factor.
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the maximum squared length of a vector in a compact subgroup orbit.

## Sources

- J. Funke and J. Millson, [*Boundary behavior of special cohomology classes arising from the Weil representation*](https://www.maths.dur.ac.uk/users/jens.funke/FMrestrictionfinalversion.pdf#page=7), final author manuscript of 18 May 2012, §2.1, pp. 7–8. The setup takes $m=p+q$ and signature $(p,q)$. On p. 8, just before (2.1), the authors identify the stabilizer of the positive coordinate plane in the identity component as a maximal compact subgroup, with factors $\mathrm{SO}(p)$ and $\mathrm{SO}(q)$.
- [Funke's publication list](https://www.maths.dur.ac.uk/users/jens.funke/) identifies the published article: J. Funke and J. Millson, [*Boundary behaviour of special cohomology classes arising from the Weil representation*](https://www.cambridge.org/core/product/9899A9B2FEB5608B2E9013BB4EDC84E4), *Journal of the Institute of Mathematics of Jussieu* 12 (2013), no. 3, pp. 571–634 (not read; unverified).
- J. Funke and J. Millson, [*Boundary behavior of special cohomology classes arising from the Weil representation*](https://arxiv.org/pdf/0811.0856v1), arXiv:0811.0856v1 (2008), §2.1, p. 9, the stabilizer immediately before (2.1).
- V. S. Varadarajan, [*Spinors*](https://www.math.ucla.edu/~vsv/papers/ch5.pdf), Chapter 5, author PDF dated 30 July 2003, §5.3, proof of Theorem 5.3.7, p. 34, for the block subgroup when both indices are at least two.
