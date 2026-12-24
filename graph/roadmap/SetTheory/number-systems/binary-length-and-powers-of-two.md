# Binary length and powers of two

For a natural number $n$, let $\ell(n)$ be the number of digits in its binary expansion without leading zeros. Use the empty expansion for zero, so $\ell(0)=0$.

For all natural numbers $n$ and $b$,

$$
\ell(n)\le b \quad\Longleftrightarrow\quad n<2^b.
$$

This includes $b=0$, when zero is the only number that fits.

## Sources

- Mathlib, [`Nat.size_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Size.lean#L75-L84), with the [binary size](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Bits.lean#L124-L132), [zero convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Size.lean#L36-L37) and [bit-list length](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Size.lean#L100-L104).
