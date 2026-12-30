# Weighted triangle inequality for pretentious distance

Let $P$ be a finite set of primes and let $w_p \ge 0$ be a real weight for each $p \in P$.
For complex families $a,b$ indexed by $P$ with $|a_p|,|b_p|\le 1$, write

$$
D_w(a,b) = \left(\sum_{p\in P} w_p\bigl(1-\operatorname{Re}(a_p\overline{b_p})\bigr)\right)^{1/2}.
$$

For any three such families $a,b,c$,

$$
D_w(a,c) \le D_w(a,b) + D_w(b,c).
$$

The empty sum is zero. No multiplicativity is required. The usual pretentious distance to a real cutoff $x$ has $P=\{p\text{ prime}:p\le x\}$ and $w_p=1/p$.

## Depends on

- [Prime numbers](../../primes-primality/prime-number.md)
- [Pretentious distance with reciprocal prime weights](pretentious-distance-multiplicative.md)

## Proof depends on

- [The triangle inequality in a normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Expansion

- The squared Euclidean distance formula for unit vectors with prescribed complex coordinates and mutually orthogonal remaining components.
- The squared norm of a finite family of Euclidean vectors with nonnegative weights.

## Sources

The weighted triangle inequality is derived here.

- Mathlib, [complex absolute value](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Norm.lean#L28-L31), `Complex.instNorm`, for the norm convention only.
