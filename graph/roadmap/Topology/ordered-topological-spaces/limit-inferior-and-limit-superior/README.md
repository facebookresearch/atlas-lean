# Limit inferior and limit superior

Let $u$ take values in a conditionally complete linear order with the order topology, and let $F$ be a filter on its domain. Assume $u$ is eventually bounded above and eventually bounded below along $F$. If its limit inferior and limit superior along $F$ are both $a$, then $u$ converges to $a$ along $F$.

## Idea

The limit inferior controls the eventual lower bounds and the limit superior controls the eventual upper bounds. When they meet, every order neighbourhood of their common value eventually contains the values of the function.

## Statements

- [Convergence when the two filter limits agree (`tendsto_of_liminf_eq_limsup`)](convergence-when-the-two-filter-limits-agree.md)

## In Mathlib

- [An upper bound for the limit superior of a sum in a densely ordered conditionally complete ordered additive group under filter bounds](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Order/LiminfLimsup.lean#L56 "limsup_add_le")
