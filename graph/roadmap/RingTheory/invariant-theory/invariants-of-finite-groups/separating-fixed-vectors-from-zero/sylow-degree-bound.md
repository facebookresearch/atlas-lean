# The Sylow order is the degree bound for separating fixed vectors from zero

Fix an algebraically closed field $k$ and a finite group $G$. For a finite-dimensional $kG$-module $V$, write $V^G=\{v\in V:gv=v\text{ for every }g\in G\}$. On $k[V]=\operatorname{Sym}_k(V^*)$, the induced action is $(g\cdot f)(v)=f(g^{-1}v)$; write $k[V]^G$ for the invariant polynomials.

Let $\delta(G,V)$ be the least integer $d\ge 0$ with the following property: for each nonzero $v\in V^G$, there is a homogeneous $f\in k[V]^G$ of degree between $1$ and $d$ inclusive such that $f(v)\ne 0$. The polynomial may depend on $v$; its positive degree ensures $f(0)=0$. Let $\delta(G)$ be the supremum of $\delta(G,V)$ over all finite-dimensional $kG$-modules $V$ over this fixed field.

In positive characteristic $p$ dividing $|G|$, take $P$ to be a Sylow $p$-subgroup of $G$. In characteristic zero, or in characteristic $p>0$ not dividing $|G|$, take $P=\{1\}$. Then

$$
\delta(G)=|P|.
$$

## Depends on

- $k$ is an [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md), and the two cases of the answer are distinguished by its [Characteristic](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md).
- $G$ is a finite [Group](../../../../GroupTheory/group-basics/group.md), and $k[V]=\operatorname{Sym}_k(V^*)$ is [The symmetric algebra of a semimodule](../../../../LinearAlgebra/multilinear-algebra/tensor-symmetric-powers-algebras-and-finite-tensor-families/tensor-algebras/symmetric-algebras-of-modules/symmetric-algebra.md) of the dual space.
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) and [Fixed points of an action](../../../../GroupTheory/permutation-groups/group-actions/fixed-points-of-an-action.md) specify the modules in the supremum and the subspace of vectors on which nonvanishing is required.
- [The fixed subring of a group action](../fixed-subring.md) for the action on $k[V]$, with the positive-degree and finite-group fixed-vector conventions of Elmer–Kohls (v1, pp. 1–2).
- [Sylow p-subgroup: a maximal p-subgroup](../../../../GroupTheory/sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md) specifies the subgroup whose order appears in positive characteristic, with the trivial-subgroup convention of Theorem 1.1 and Proposition 2.5 (v1, pp. 2, 5).

## Proof depends on

- Proposition 2.4 (v1, p. 4) shows that the supremum is attained on the regular representation $kG$ by embedding each module into a finite direct sum of copies of $kG$ and applying the submodule and direct-sum bounds of Propositions 2.1–2.2.
- Proposition 2.5 (v1, p. 5) computes $\delta(G,kG)=|P|$: [Orbit sums form a basis of the invariant subspace](../../../../GroupTheory/characters-of-finite-groups/permutation-characters/orbits-and-double-transitivity/orbit-sums-basis-of-the-invariants.md) applies to the permuted monomials of each degree, and the [Orbit–stabilizer formula: the length of an orbit is the index of a stabilizer](../../../../GroupTheory/permutation-groups/group-actions/orbit-stabilizer-formula.md) gives the value of each such orbit sum at the sum of the standard basis vectors of $kG$.

## Expansion

Formalize Theorem 1.1 for the uniform degree bound over modules, combining the regular-representation reduction with its Sylow-order calculation.

## Sources

- Jonathan Elmer and Martin Kohls, [*Zero-separating invariants for finite groups*](https://doi.org/10.1016/j.jalgebra.2014.03.044), *Journal of Algebra* **411** (2014), 92–113. Locators for [arXiv:1308.0991v1](https://arxiv.org/abs/1308.0991v1): definitions of the two degree bounds, pp. 1–2; Theorem 1.1, p. 2; Propositions 2.1–2.4, p. 4; Proposition 2.5 and proof of Theorem 1.1, p. 5.
