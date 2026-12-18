# Alternating dimensions in a finite exact sequence

Let $D$ be a division ring and $n\geq0$ an integer. Let $V_0,\ldots,V_{n+1}$ be finite-dimensional left $D$-vector spaces and $f_i:V_i\to V_{i+1}$ linear for $0\leq i\leq n$. Suppose $f_0$ is injective, $f_n$ is surjective and $\operatorname{im}f_i=\ker f_{i+1}$ for every $0\leq i<n$. Then

$$
\sum_{i=0}^{n+1}(-1)^i\dim_D V_i=0.
$$

## Sources

- Mathlib, [`Module.sum_neg_one_pow_finrank_eq_zero_of_exact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Exact/Sequence.lean#L32-L41).
