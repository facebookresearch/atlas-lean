# Composition of flat ring maps

Let $f\colon R\to S$ and $g\colon S\to T$ be unital homomorphisms of commutative rings. If $S$ is flat over $R$ via $f$ and $T$ is flat over $S$ via $g$, then $g\circ f$ is flat. That is, $T$ is flat as an $R$-module for the action $r\cdot t=g(f(r))t$ for $r\in R$ and $t\in T$.

The general module statement is [Flatness after restriction of scalars](../flat-modules-and-exact-tensor-products/flatness-after-restricting-scalars.md) (`Module.Flat.trans`).

## Sources

- The Mathlib Community, *mathlib4*, [`RingHom.Flat.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RingHom/Flat.lean#L45-L47), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
