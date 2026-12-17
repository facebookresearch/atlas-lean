# $\mathrm{PSL}_2(\mathbb F_2)$ is isomorphic to $S_3$

Over the two-element field $\mathbb F_2$, the group $\mathrm{PSL}_2(\mathbb F_2)$ is isomorphic to the symmetric group $S_3$ on three letters.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Projective special linear group](../../../orders-and-spectra/element-orders-of-extensions-of-projective-linea/psl.md)
- [Symmetric group: the group of permutations of a set](../../../automorphisms/automorphism-groups/symmetric-group.md)
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Center of the general linear group and its action on lines](../centers-and-orders/general-linear-center.md)
- [Center of the special linear group](../centers-and-orders/special-linear-center.md)
- [Projective space of a vector space over a division ring](../../../../Geometry/affine-and-projective-geometry/projective-spaces-and-incidence/projective-space-of-a-vector-space.md)
- [Order of the projective special linear group over a finite field](../centers-and-orders/projective-special-linear-order.md)
- [Order of the special linear group over a finite field](../centers-and-orders/special-linear-order.md)
- [A group action is a homomorphism to the symmetric group](../../../permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md)
- [First isomorphism theorem for groups](../../../group-basics/first-isomorphism-groups.md)
- [Number of permutations of a finite type](../../../../Combinatorics/permutations/card-perm.md)

## Sources

- Keith Conrad, [*Simplicity of $\mathrm{PSL}_n(F)$*](https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf), §1, p. 1.
- Peter J. Cameron, [*Notes on finite group theory*](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013, §2.3.2, p. 59, case $q=2$.
- Mathlib ([scalar criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L369 "Matrix.SpecialLinearGroup.mem_center_iff"); [center under inclusion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Basic.lean#L82 "Matrix.SpecialLinearGroup.toGL_mem_center_iff")): over a commutative ring $R$ and for every natural number $n$, a matrix $A\in\mathrm{SL}_n(R)$ is central exactly when $A=rI_n$ for some $r\in R$ with $r^n=1$, and exactly when its image is central in $\mathrm{GL}_n(R)$.
