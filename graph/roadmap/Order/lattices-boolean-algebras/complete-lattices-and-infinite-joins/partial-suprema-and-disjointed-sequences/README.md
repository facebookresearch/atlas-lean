# Partial suprema and disjointed sequences

Let $I$ be a preorder with a finite enumeration of each lower ray and $L$ a join semilattice. The partial suprema of $f:I\to L$ form the monotone map sending $i\in I$ to the finite join of all $f(j)$ with $j\le i$. This join has at least one term because $i\le i$.

## Idea

For a sequence of real numbers this construction tracks the running maximum, without requiring each new term to be a record. For a sequence of sets, keep at each stage only the elements appearing there for the first time. These pieces are disjoint, but their [running unions agree with the original ones](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Disjointed.lean#L118 "partialSups_disjointed").

## Statements

- [Partial suprema of an indexed family (`partialSups`)](partial-suprema-of-an-indexed-family.md).
- [Accumulated unions of sets (`Set.accumulate`)](accumulated-unions-of-sets.md). For set-valued data, this presents the running union directly without requiring finite lower rays.
- [Accumulated intersections of sets (`Set.dissipate`)](accumulated-intersections-of-sets.md). This presents the dual running intersection for set-valued data.
