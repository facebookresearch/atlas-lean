# Generalized Noether numbers in the cyclic index-two case

Let $G$ be a finite noncyclic group containing a cyclic subgroup of index two. Fix an algebraically closed field $F$ whose characteristic is zero or a prime not dividing $|G|$, and an integer $k\ge1$.

For a finite-dimensional $F$-representation $V$ of $G$, let $R=\operatorname{Sym}_F(V^*)^G$ be its polynomial invariant ring with the usual grading by degree. Write $R_+=\bigoplus_{j>0}R_j$. The generalized Noether number $\beta_k(G)$ is the supremum, over these representations, of the top nonzero degrees of the graded spaces $R_+/(R_+)^{k+1}$. Equivalently, the supremum runs over degrees in which at least one such quotient has a nonzero component.

The exact value is

$$
\beta_k(G)=\frac{k|G|}{2}+
\begin{cases}
2 & \text{if } G\cong\mathrm{Dic}_{4n}\text{ for even }n\ge2,\\
2 & \text{if } G\cong C_r\rtimes C_4\text{ for odd }r>1\text{ with the inversion action},\\
1 & \text{otherwise}.
\end{cases}
$$

Here $C_m$ denotes a cyclic group of order $m$. In the semidirect product a generator of $C_4$ sends each element of $C_r$ to its inverse. The dicyclic group of order $4n$ has presentation

$$
\mathrm{Dic}_{4n}=\langle a,b\mid a^{2n}=1,\ b^2=a^n,\ bab^{-1}=a^{-1}\rangle.
$$

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md) gives the coefficient field, and [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md) the hypothesis on $F$ used in §2 of the cited paper.
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md), for the condition that the characteristic of $F$ is zero or a prime not dividing $|G|$.
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) and the group action $G\to\mathrm{GL}(V)$ described in [Semisimple representation](../../../../RepresentationTheory/representations-of-groups/semisimple-representations/semisimple-representation.md) specify which representations enter the supremum.
- [The fixed subring of a group action](../../invariants-of-finite-groups/fixed-subring.md) is taken in the symmetric algebra on the linear dual $V^*$ with its induced action.
- [The symmetric algebra of a semimodule](../../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/symmetric-algebra.md), for $\operatorname{Sym}_F(V^*)$.
- [Ideal of a ring](../../../commutative-rings/ideal.md) applies to the positive-degree ideal $R_+$; its $(k+1)$st power is spanned by products of $k+1$ positive-degree invariants.
- [Quotient module](../../../../Algebra/modules/quotient-module.md) and [Quotient Grading](../../../commutative-rings/homogeneous-ideals-and-their-radicals/quotient-grading.md) describe the graded factor space whose highest nonzero degree is used in §2, pp. 2–3.
- [Cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) and [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md) give the group hypothesis; [Semidirect product of groups](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md) gives the construction in the second exceptional family.

## Proof depends on

- [A subgroup of index two is normal](../../../../GroupTheory/group-basics/cosets-index-and-normality/index-two-subgroup-is-normal.md), and [A group of prime order is cyclic](../../../../GroupTheory/group-basics/cyclic-groups/group-of-prime-order-is-cyclic.md) identifies its order-two quotient with $C_2$, allowing Theorem 3.3 to be applied; the lower bound uses $\beta_k(C_m)=km$ and the [Davenport constant of the group of order two](../../../../Combinatorics/additive-combinatorics/zero-sum-subset-sums/weighted-davenport-constant/part-01/weighted-davenport-singleton-one-zmod-tw.md).
- Propositions 10.1–10.2 organize the possibilities for $G$ by the structure of its Sylow $2$-subgroup, and Lemma 2.1 supplies the index-dependent upper bound used in those cases.
- Corollary 5.6 gives the [Dihedral group](../../../../GroupTheory/group-basics/products-and-standard-examples/dihedral-group.md) computation; Theorem 8.4, Proposition 9.1 and Theorem 9.3 supply the other values used in §10, including the dicyclic case and odd prime cyclic factors paired with the [Quaternion group](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/groups-of-small-order/quaternion-group.md).

## Expansion

Formalize the two exceptional families and the remaining case in Cziszter–Domokos, Theorem 10.3.

## Sources

- K. Cziszter and M. Domokos, [*The Noether number for the groups with a cyclic subgroup of index two*](https://doi.org/10.1016/j.jalgebra.2013.09.044), *Journal of Algebra* **399** (2014), 546–560. Locators for [arXiv:1205.3011v1](https://arxiv.org/abs/1205.3011v1): §2, field convention and generalized Noether numbers, pp. 2–3; dicyclic presentation, §9, p. 13; Theorem 10.3 and proof, §10, pp. 16–17.
- Mathlib, [Module.Dual](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dual/Defs.lean#L60 "Module.Dual") and [SymmetricAlgebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SymmetricAlgebra/Basic.lean#L50 "SymmetricAlgebra"), for the linear dual and symmetric algebra, not the numerical theorem.
