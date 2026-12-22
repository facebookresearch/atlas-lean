# Adjoining an identity to a semigroup

If $S$ is a semigroup, adjoining an extra element $e$ gives a monoid on the disjoint union of $S$ and $\{e\}$. Two old elements multiply as in $S$ and $ex=xe=x$ for every element of the enlarged set. Its identity is $e$, and its natural powers are repeated multiplication with zeroth power $e$.

## Idea

Even if the original semigroup already has an identity, its copy is not the new identity. A multiplicative map to a unital target extends by sending the extra element to the target identity.

Sources:

- [Mathlib, `WithOne.instMonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/WithOne/Defs.lean#L177 "WithOne.instMonoid").
- [Mathlib, `WithOne.coe_ne_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/WithOne/Defs.lean#L140 "WithOne.coe_ne_one").
- [Mathlib, `WithOne.lift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/WithOne/Basic.lean#L57 "WithOne.lift").

## Statements

- [The monoid obtained by adding a fresh identity](the-monoid-obtained-by-adding-a-fresh-identity.md)
- [Extending a multiplicative map across the new identity](extending-a-multiplicative-map-across-the-new-id.md) — This characterizes maps out of the construction and still applies when the original multiplication is not associative.
