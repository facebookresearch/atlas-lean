# $\mathrm{PSL}_2(\mathbb F_4)$ and $\mathrm{PSL}_2(\mathbb F_5)$ are isomorphic to $A_5$

Let $\mathbb F_4$ and $\mathbb F_5$ denote fields of orders four and five, respectively. The following three groups are isomorphic:

$$
\mathrm{PSL}_2(\mathbb F_4)\;\cong\;\mathrm{PSL}_2(\mathbb F_5)\;\cong\;A_5,
$$

where $A_5$ is the group of even permutations of five letters.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Projective special linear group](../../../orders-and-spectra/element-orders-of-extensions-of-projective-linea/psl.md)
- [Alternating group on a finite set](../../../permutation-groups/symmetric-groups/alternating-group.md)
- [Isomorphism of groups](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Order of the projective special linear group over a finite field](../centers-and-orders/projective-special-linear-order.md)
- [Order of the special linear group over a finite field](../centers-and-orders/special-linear-order.md)
- [Simplicity of the projective special linear group in degree two](simplicity-in-degree-two.md)
- [A simple group of order 60 is isomorphic to A₅](../../../finite-simple-groups/composition-series-and-the-holder-program/a-simple-group-of-order-sixty-is-isomorphic-to-a5.md)

## Sources

- Peter J. Cameron, *Classical Groups*, Chapter 2, §2.5, Theorem 2.11(a), p. 22, and Exercise 2.7(b), p. 24.

- Peter J. Cameron, [*Notes on finite group theory*](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf), October 2013, §2.3.2, p. 59, cases $q=4$ and $q=5$, where $q$ is the order of the field.
- Mathlib ([scalar criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L369 "Matrix.SpecialLinearGroup.mem_center_iff"); [center under inclusion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Basic.lean#L82 "Matrix.SpecialLinearGroup.toGL_mem_center_iff")): over a commutative ring $R$ and for every natural number $n$, a matrix $A\in\mathrm{SL}_n(R)$ is central exactly when $A=rI_n$ for some $r\in R$ with $r^n=1$, and exactly when its image is central in $\mathrm{GL}_n(R)$.
- Mathlib ([sign from cycle type](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Cycle/Type.lean#L164 "Equiv.Perm.sign_of_cycleType"); [alternating-group membership](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Alternating.lean#L89 "Equiv.Perm.mem_alternatingGroup")): for a permutation $g$ of a finite set, if the $k$ nontrivial cycles of $g$ have total length $s$, then $\operatorname{sign}(g)=(-1)^{s+k}$, and $g$ lies in the alternating group exactly when $\operatorname{sign}(g)=1$. Cameron, *Notes on finite group theory* (§1.2.3, Proposition 1.2.7 and the preceding definition, pp. 14–15), defines the parity of $g\in S_n$ as the parity of $n-c(g)$, where $c(g)$ is the number of cycles of $g$ including cycles of length $1$, and $A_n$ as the kernel of the parity homomorphism, which he states is onto $C_2$ for $n\ge 2$.
