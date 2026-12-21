# Regular and singular cardinals

A cardinal $c$ is regular when it is at least countably infinite and $c$ is at most the cofinality of the least ordinal of cardinality $c$.

## Idea

That cofinality cannot exceed $c$, so regularity amounts to equality in the infinite case. An infinite cardinal with smaller cofinality is singular.

## Statements

- [Regularity of an infinite cardinal (`Cardinal.IsRegular`)](regularity-of-an-infinite-cardinal.md).

## In Mathlib

- [The cofinality equals the original regular cardinal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/Regular.lean#L46 "Cardinal.IsRegular.cof_ord").
