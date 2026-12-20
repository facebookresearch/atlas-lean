# Minimal and maximal elements

Let $X$ be a preorder, $P$ a predicate on $X$, and $x\in X$. Say $x$ is minimal for $P$ if $P(x)$ holds and each $y$ with $P(y)$ and $y\le x$ satisfies $x\le y$. This is equivalent to $P(x)$ holding while $P(y)$ fails for every $y<x$, where $y<x$ means $y\le x$ but not $x\le y$.

## Idea

Distinct points of a preorder can lie below each other. Such ties do not disqualify either point from minimality.

## Statements

- [Testing minimality by strict predecessors (`minimal_iff_forall_lt`)](testing-minimality-by-strict-predecessors.md).
- [Nonmaximality passes from a subset to its ambient order (`Set.not_isMax_coe`)](nonmaximality-passes-from-a-subset-to-its-ambien.md). This applies the dual strict-successor test when passing from a subset to its ambient preorder.
- [A function into a well-founded preorder attains a minimal value on every nonempty predicate (`exists_minimalFor_of_wellFoundedLT`)](exists-minimal-for-well-founded.md).
