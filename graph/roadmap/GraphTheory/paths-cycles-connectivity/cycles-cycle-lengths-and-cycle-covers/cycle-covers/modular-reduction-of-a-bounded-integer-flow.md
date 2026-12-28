# A bounded nowhere-zero integer flow reduces to a nowhere-zero modular flow

Let $G$ be a finite loopless multigraph with an orientation, and let $m$ be a positive integer. If an integer flow $f$ satisfies $0<|f(e)|<m$ for every edge $e$, then reducing each $f(e)$ modulo $m$ gives a nowhere-zero flow on the same orientation with values in $\mathbb Z/m\mathbb Z$.

## Expansion

A good expansion first compares the statement with the passage of the book cited below. The proof needs no further pages: reduction preserves conservation, and each bounded nonzero label has a nonzero residue.

## Depends on

- [Nowhere-zero group flows on loopless multigraphs](nowhere-zero-group-flows-on-multigraphs.md)

## Proof depends on

None.

## Sources

- R. Diestel, *Graph Theory*, 6th ed. (2025), §6.3, the text before Theorem 6.3.3 (not read; unverified), for the statement.
- Mathlib, `Mathlib/Data/ZMod/Basic.lean`, `ZMod.intCast_zmod_eq_zero_iff_dvd`, for the kernel of reduction.
