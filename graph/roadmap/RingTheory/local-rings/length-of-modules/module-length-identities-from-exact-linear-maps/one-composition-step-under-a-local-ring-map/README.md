# One composition step under a local ring map

Let $A\to B$ be a local homomorphism of commutative local rings with identity, with residue fields $k$ and $l$, and let $M$ be a $B$-module with its compatible $A$-action. If $P\subsetneq Q$ are $B$-submodules of $M$ with no $B$-submodule strictly between them, then $\ell_A(Q)=\ell_A(P)+\ell_k(l)$, with lengths and the dimension of $l$ over $k$ taken in $\mathbb N\cup\{\infty\}$.

## Idea

Two adjacent submodules have a simple quotient over the original ring. What does that one step contribute after changing scalars? Restriction measures the extension of residue fields; flat extension measures the closed fiber $B/\mathfrak m_A B$. Neither operation is asserted to preserve adjacency. Summing over a composition series gives the full-module formulas.

## Statements

- [Restricting scalars on a simple subquotient](restricting-scalars.md): the main statement.
- [Flat base change on a simple subquotient](extending-scalars.md)

## Related results

- [Length of a module](../../../graduate-commutative-algebra/filtrations-and-hilbert-functions/module-length.md)

## In Mathlib

- [A cover of submodules is a step with a simple quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/Basic.lean#L122 "covBy_iff_quot_is_simple")
- [Length under a local change of scalars and the residue-field degree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Length.lean#L54 "IsLocalRing.length_restrictScalars")
- [Length after flat local extension of scalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Length.lean#L105 "IsLocalRing.length_baseChange")
