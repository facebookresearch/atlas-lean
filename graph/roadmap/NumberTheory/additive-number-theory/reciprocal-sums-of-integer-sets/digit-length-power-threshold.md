# Lower power threshold for digit length

Let $b\ge2$ be an integer and let $k,n$ be nonnegative integers. Write $\ell_b(n)$ for the length of the base-$b$ digit list without leading zeros, using the empty list for $0$. Then

$$k<\ell_b(n)\quad\Longleftrightarrow\quad b^k\le n.$$

## Sources

- Mathlib, [`Nat.lt_digits_length_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Digits/Lemmas.lean#L81-L84).
