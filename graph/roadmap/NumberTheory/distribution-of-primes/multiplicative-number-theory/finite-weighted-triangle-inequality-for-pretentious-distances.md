# Finite weighted triangle inequality for pretentious distances

Let $P$ be a finite set of primes, and fix a real weight $w_p\ge 0$ for each $p\in P$. For complex families $a,b$ on $P$ with $|a_p|,|b_p|\le 1$, define

$$
D_w(a,b)=\sqrt{\sum_{p\in P} w_p\bigl(1-\operatorname{Re}(a_p\overline{b_p})\bigr)}
$$

using the nonnegative square root. For any three such families $a,b,c$ on the same $P$ with the same weights,

$$
D_w(a,c)\le D_w(a,b)+D_w(b,c).
$$

No multiplicativity is required. If $P$ is empty or all the weights vanish, all three distances are zero. The inequality does not require $D_w(a,a)=0$.

For a real cutoff $x$, the usual pretentious distance uses $P=\{p\text{ prime}:p\le x\}$ and $w_p=1/p$. The unit disk bounds are needed only at those primes.

## Depends on

- [Prime number](../../primes-primality/prime-number.md)
- [Pretentious distance with reciprocal prime weights](pretentious-distance-multiplicative.md)

## Proof depends on

- [Three unit disk coordinates with orthogonal slack coordinates](three-unit-disk-coordinates-with-orthogonal-slack-coordinates.md)
- [The triangle inequality in a normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Sources

The weighted triangle inequality is derived here.

- Mathlib, [complex absolute value](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Norm.lean#L28-L31), `Complex.instNorm`, for the norm convention only (not read; unverified).
