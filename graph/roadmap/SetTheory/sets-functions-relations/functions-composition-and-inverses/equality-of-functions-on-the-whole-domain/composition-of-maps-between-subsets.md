# Composition of maps between subsets

Let $f\colon X\to Y$ and $g\colon Y\to Z$ be functions, and let $S\subseteq X$, $T\subseteq Y$ and $U\subseteq Z$. Suppose that $g(y)\in U$ for every $y\in T$ and $f(x)\in T$ for every $x\in S$. Then

$$
(g\circ f)(x)\in U \qquad\text{for every }x\in S.
$$

The subsets may be empty. In particular, the conclusion is vacuous when $S$ is empty.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Set.MapsTo.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Function.lean#L149-L150 "Set.MapsTo.comp").
