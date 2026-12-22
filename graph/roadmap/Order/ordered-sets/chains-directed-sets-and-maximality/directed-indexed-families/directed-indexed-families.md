# Directed indexed families

Let $I$ be an indexing sort (a type or a proposition), $X$ a type, $R$ a binary relation on $X$, and $f:I\to X$ a family. The family is directed for $R$ if for every $i,j\in I$ there is a $k\in I$ with both $f(i)\mathrel{R} f(k)$ and $f(j)\mathrel{R} f(k)$. The condition is vacuous for empty $I$.

## Sources

- Mathlib, [`Directed`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Directed.lean#L45 "Directed").
