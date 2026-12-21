# Comparing free generators via abelianization

Let $X,Y$ be sets and let $e:F(X)\to F(Y)$ be a group isomorphism between the free groups on these sets. The construction produces a bijection $X\to Y$: pass from $e$ to the induced isomorphism of free abelian groups, transport the $X$-indexed basis along the resulting integral linear isomorphism, and compare its index set with that of the standard $Y$-indexed basis. Neither alphabet is required to be finite or nonempty.

## Idea

The image of a generator under $e$ can be a whole word rather than a single letter. Comparing bases after abelianization avoids having to pick a letter from that word.

Source: Mathlib, [Equiv.ofFreeGroupEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/GeneratorEquiv.lean#L37 "Equiv.ofFreeGroupEquiv").

## Statements

- [An alphabet bijection constructed from a free-group isomorphism](alphabet-bijection.md) — `Equiv.ofFreeGroupEquiv`.
