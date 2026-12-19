# Coefficients of the truncation of a formal power series

Let $R$ be a semiring with identity, not necessarily commutative, and let $x$ commute with the coefficients. For a series $f=\sum_{j\ge0}a_jx^j$ over $R$ and integers $m,n\ge0$, write $T_n(f)$ for its truncation to a polynomial at the cutoff $n$. Then

$$
[x^m]T_n(f)=\begin{cases}a_m & m<n,\\ 0 & m\ge n.\end{cases}
$$

The cutoff $n=0$ retains no terms.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`PowerSeries.coeff_trunc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Trunc.lean#L62-L64), with [`PowerSeries.trunc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Trunc.lean#L49-L57) for the truncation map.
