# Membership in the span of one vector

Let $R$ be a semiring and let $M$ be a left $R$-module with addition making $M$ a commutative monoid. For $x,y \in M$, the vector $x$ belongs to the [span](../span.md) of $\{y\}$ over $R$ if and only if there is a scalar $a \in R$ such that $a \cdot y = x$. Neither vector is required to be nonzero.

## Sources

- Mathlib, [`Submodule.mem_span_singleton`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Span/Defs.lean#L446-L456) in `Mathlib.LinearAlgebra.Span.Defs`.
