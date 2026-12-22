# Bounding recurrences by a monotone map

Let $f$ be a monotone self-map of a preorder and $x,y$ sequences with $x(0)\le y(0)$. For a natural $n$, if $x(k+1)\le f(x(k))$ and $f(y(k))\le y(k+1)$ for all $k<n$, then $x(n)\le y(n)$.

## Sources

- Mathlib, [`Monotone.seq_le_seq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Iterate.lean#L45 "Monotone.seq_le_seq").
