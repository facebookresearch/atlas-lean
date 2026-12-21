# Pointwise scalar actions on submonoids

Let $A$ and $M$ be monoids. Suppose $A$ acts on $M$, with each scalar acting by a map preserving multiplication and identity. The induced action of $A$ on the submonoids of $M$ sends $(a,S)$ to the submonoid with carrier $\{a\cdot x:x\in S\}$, using the identity and multiplication of $M$. The identity scalar fixes $S$, and acting by $ab$ is acting by $b$ and then by $a$.

## Idea

To act on a generated submonoid, one need only act on its generators: closing the transformed generating set gives the entire transformed submonoid.

Sources:

- [Mathlib, `Submonoid.pointwiseMulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Pointwise.lean#L224 "Submonoid.pointwiseMulAction").
- [Mathlib, `Submonoid.smul_closure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Pointwise.lean#L254 "Submonoid.smul_closure").

## Statements

- [The action induced on multiplication-closed subsets containing one](the-action-induced-on-multiplication-closed-subs.md)
- [Scalar action commutes with generating a submonoid](scalar-action-commutes-with-generating-a-submono.md) — This computes the pointwise action on a submonoid specified by generators.

## In Mathlib

- [The inverse-scalar membership test for a nonzero scalar in a group with zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Submonoid/Pointwise.lean#L36 "Submonoid.mem_pointwise_smul_iff_inv_smul_mem₀")
