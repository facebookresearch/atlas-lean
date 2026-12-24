# Lifting intermediate values of monotone surjections

Let $f:X\to Y$ be a surjective monotone function from a linear order to a partial order; monotone means it preserves weak comparison. For any $a,b\in X$, each $y\in Y$ strictly between $f(a)$ and $f(b)$ in that order has a preimage $x$ with $a<x<b$.

## Sources

- Mathlib, [`surjOn_Ioo_of_monotone_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/SurjOn.lean#L29 "surjOn_Ioo_of_monotone_surjective").
