# Eventual truth for a curried filter

Let $F$ and $G$ be filters on types $X$ and $Y$, respectively. An eventual condition is one whose truth set belongs to the filter. A predicate on pairs holds eventually in the curried filter of $F$ and $G$ exactly when, eventually for $x$ in $F$, it holds eventually for $y$ in $G$ at $(x,y)$. This is the defining property of the curried filter: its members are the sets $S$ of pairs for which, eventually for $x$ along $F$, the condition $(x,y)\in S$ holds eventually for $y$ along $G$.

## Sources

- Mathlib, [`Filter.eventually_curry_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/Curry.lean#L58 "Filter.eventually_curry_iff").
