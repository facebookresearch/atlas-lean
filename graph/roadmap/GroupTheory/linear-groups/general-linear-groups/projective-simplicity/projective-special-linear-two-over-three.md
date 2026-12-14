# $\mathrm{PSL}_2(\mathbb F_3)$ is isomorphic to $A_4$

Over the three-element field $\mathbb F_3$, the group $\mathrm{PSL}_2(\mathbb F_3)$ is isomorphic to the alternating group $A_4$ on four letters.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Projective special linear group](../../../orders-and-spectra/element-orders-of-extensions-of-projective-linea/psl.md)
- [Alternating group on a finite set](../../../permutation-groups/symmetric-groups/alternating-group.md)
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Center of the general linear group and its action on lines](../centers-and-orders/general-linear-center.md)
- [Center of the special linear group](../centers-and-orders/special-linear-center.md)
- [Projective space of a vector space over a division ring](../../../../Geometry/affine-and-projective-geometry/projective-spaces-and-incidence/projective-space-of-a-vector-space.md)
- [Order of $\mathrm{PSL}_2$ over a finite field of odd characteristic](../../dickson-s-classification-of-finite-subgroups-of/card-projective-special-linear-group-fin.md)
- [A group action is a homomorphism to the symmetric group](../../../permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md)
- [First isomorphism theorem for groups](../../../group-basics/first-isomorphism-groups.md)
- [Number of permutations of a finite type](../../../../Combinatorics/permutations/card-perm.md)
- [Index of a subgroup](../../../group-basics/cosets-index-and-normality/subgroup-index.md)
- [The alternating group is the only subgroup of index two of the symmetric group](../../../finite-simple-groups/composition-series-and-the-holder-program/the-alternating-group-is-the-only-subgroup-of-index-two.md)

## Sources

- Keith Conrad, [*Simplicity of $\mathrm{PSL}_n(F)$*](https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf), §1, p. 1.
- Peter J. Cameron, [*Notes on finite group theory*](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013, §2.3.2, p. 59, case $q=3$.
- Mathlib ([scalar criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L369 "Matrix.SpecialLinearGroup.mem_center_iff"); [center under inclusion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Basic.lean#L82 "Matrix.SpecialLinearGroup.toGL_mem_center_iff")): over a commutative ring $R$ and for every natural number $n$, a matrix $A\in\mathrm{SL}_n(R)$ is central exactly when $A=rI_n$ for some $r\in R$ with $r^n=1$, and exactly when its image is central in $\mathrm{GL}_n(R)$.
- Mathlib ([sign from cycle type](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Cycle/Type.lean#L164 "Equiv.Perm.sign_of_cycleType"); [alternating-group membership](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating.lean#L89 "Equiv.Perm.mem_alternatingGroup")): for a permutation $g$ of a finite set, if the $k$ nontrivial cycles of $g$ have total length $s$, then $\operatorname{sign}(g)=(-1)^{s+k}$, and $g$ lies in the alternating group exactly when $\operatorname{sign}(g)=1$. Cameron (§1.2.3, Proposition 1.2.7 and the preceding definition, pp. 14–15) defines the parity of $g\in S_n$ as the parity of $n-c(g)$, where $c(g)$ is the number of cycles of $g$ including cycles of length $1$, and $A_n$ as the kernel of the parity homomorphism, which he states is onto $C_2$ for $n\ge 2$.
