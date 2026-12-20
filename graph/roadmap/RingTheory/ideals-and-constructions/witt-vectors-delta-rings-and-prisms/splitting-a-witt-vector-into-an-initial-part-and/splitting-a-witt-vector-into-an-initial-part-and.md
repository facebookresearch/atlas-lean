# Splitting a Witt vector into an initial part and a tail

Let $p$ be prime, $R$ a commutative ring, $x$ a $p$-typical Witt vector over $R$, and $n$ a natural number. Form one Witt vector by keeping the coordinates of $x$ with index less than $n$ and zeroing the rest; form another by keeping the coordinates with index at least $n$ and zeroing the rest. Their sum, using Witt addition, is $x$. Indices start at zero, so when $n=0$ the initial part is zero.

## Sources

- Mathlib, [`WittVector.init_add_tail`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/InitTail.lean#L146 "WittVector.init_add_tail").
