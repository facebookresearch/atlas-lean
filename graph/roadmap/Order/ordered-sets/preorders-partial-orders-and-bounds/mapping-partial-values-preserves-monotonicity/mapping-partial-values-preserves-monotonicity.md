# Mapping partial values preserves monotonicity

Let $P$ be a preorder and $X,Y$ types. Order partial values by information: one lies below another if each value it returns is also returned by the other. Let $g$ be a monotone function from $P$ to partial values in $X$, and let $f:X\to Y$ be any function. Transforming the result of $g$ with $f$ whenever it is defined, and leaving it undefined otherwise, gives a monotone function into the partial values in $Y$.

## Sources

- Mathlib, [`Monotone.partMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Part.lean#L46 "Monotone.partMap").
