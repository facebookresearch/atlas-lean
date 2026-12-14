# $\mathrm{PSL}_2(\mathbb F_2)$ is isomorphic to $S_3$

Over the [two-element field](../../../../FieldTheory/finite-fields/finite-field-existence.md) $\mathbb F_2$, the group $\mathrm{PSL}_2(\mathbb F_2)$ ([projective special linear group](../../../orders-and-spectra/element-orders-of-extensions-of-projective-linea/psl.md)) is [isomorphic](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md) to the [symmetric group](../../../automorphisms/automorphism-groups/symmetric-group.md) $S_3$ on three letters.

## Sources

- Keith Conrad, [*Simplicity of $\mathrm{PSL}_n(F)$*](https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf), §1, p. 1.
- Peter J. Cameron, [*Notes on finite group theory*](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013, §2.3.2, p. 59, case $q=2$.
- Mathlib ([scalar criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L369 "Matrix.SpecialLinearGroup.mem_center_iff"); [center under inclusion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Basic.lean#L82 "Matrix.SpecialLinearGroup.toGL_mem_center_iff")): over a commutative ring $R$ and for every natural number $n$, a matrix $A\in\mathrm{SL}_n(R)$ is central exactly when $A=rI_n$ for some $r\in R$ with $r^n=1$, and exactly when its image is central in $\mathrm{GL}_n(R)$.
