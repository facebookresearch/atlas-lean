# A shift changes falling factorials into rising factorials

For each nonnegative integer $n$, let $D_n$ and $A_n$ be the falling and rising factorial polynomials in $\mathbb Z[T]$:

$$
D_n(T)=\prod_{i=0}^{n-1}(T-i),\qquad A_n(T)=\prod_{i=0}^{n-1}(T+i).
$$

Both empty products are $1$. The following polynomial identity holds for every $n$:

$$
D_n(T)=A_n(T-n+1).
$$

## Sources

- Mathlib, [descPochhammer_eq_ascPochhammer](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Pochhammer.lean#L362 "descPochhammer_eq_ascPochhammer").
