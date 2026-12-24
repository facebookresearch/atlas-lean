# Swapping two inputs of an alternating map

Let $R$ be a semiring and let $M$ and $N$ be left $R$-modules. The addition on $M$ need only make it a commutative monoid, while $N$ must be an abelian group under addition. Let $I$ be an index set with decidable equality and let $g:M^I\to N$ be multilinear and alternating, meaning that $g$ vanishes whenever two distinct slots have the same input.

For distinct $i,j\in I$, let $\sigma:I\to I$ exchange $i$ and $j$ and fix every other index. Then for every family $v:I\to M$,

$$
g(v\circ\sigma)=-g(v).
$$

## Sources

- Mathlib, [`AlternatingMap.map_swap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Alternating/Basic.lean#L670-L671).
