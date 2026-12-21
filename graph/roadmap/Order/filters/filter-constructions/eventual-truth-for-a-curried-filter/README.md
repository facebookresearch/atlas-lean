# Eventual truth for a curried filter

Let $F$ and $G$ be filters on types $X$ and $Y$, respectively. An eventual condition is one whose truth set belongs to the filter. A predicate on pairs holds eventually in the curried filter of $F$ and $G$ exactly when, eventually for $x$ in $F$, it holds eventually for $y$ in $G$ at $(x,y)$. This is the defining property of the curried filter: its members are the sets $S$ of pairs for which, eventually for $x$ along $F$, the condition $(x,y)\in S$ holds eventually for $y$ along $G$.

## Idea

The inner eventual set may depend on the outer input; one fixed rectangular neighbourhood is not required.

## Statements

- [Eventual truth for a curried filter (`Filter.eventually_curry_iff`)](eventual-truth-for-a-curried-filter.md).
