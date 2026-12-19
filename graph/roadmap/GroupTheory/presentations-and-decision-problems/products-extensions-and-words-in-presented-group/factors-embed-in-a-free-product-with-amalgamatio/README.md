# Factors embed in a free product with amalgamation

Let $H$ and $(G_i)_{i\in I}$ be groups and let $\varphi_i:H\to G_i$ be injective homomorphisms. Form their amalgamated free product by taking the free product of $H$ and the $G_i$ and identifying each $h\in H$ with $\varphi_i(h)$ in every factor. For every $j\in I$, the canonical map from $G_j$ to this amalgamated free product is injective. No condition is imposed on the number of factors.

## Idea

Choose representatives for the cosets of the common subgroup in each factor. A normal word separates a leading element of the base from a sequence of representatives. This keeps track of a factor element even when part of it is shared with another factor.

Source: Mathlib, [Monoid.PushoutI.NormalWord](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/PushoutI.lean#L244 "Monoid.PushoutI.NormalWord").

## Statements

- [Each factor injects after amalgamation](factor-map.md) — `Monoid.PushoutI.of_injective`.
- [The common group also injects](base-map.md) — gives the companion embedding for the common group itself, even when there is no factor to choose.
