# A basis test for a lifted filter

A family is a basis of a filter if its members belong to the filter and each filter member contains one of them. Let $F$ have basis sets $S_i$ at the admissible indices $i$, and let $g$ be monotone from subsets to filters. At each $i$, suppose $g(S_i)$ has basis sets $U_{ij}$ at its admissible indices $j$. The lift of $F$ by $g$ is the infimum, in the filter order, of $g(S)$ over all members $S$ of $F$. A set belongs to the lift of $F$ by $g$ exactly when it contains some $U_{ij}$ with both $i$ and $j$ admissible.

## Idea

First choose a basis element for the input filter, then a basic neighbourhood for the filter it produces.

## Statements

- [A basis test for a lifted filter (`Filter.HasBasis.mem_lift_iff`)](a-basis-test-for-a-lifted-filter.md).
