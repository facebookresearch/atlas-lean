# Enumerating a closed integer interval by translation

For integer endpoints $a,b$, the finite closed interval from $a$ to $b$ is the image of the natural numbers below $\max(0,b+1-a)$ under the embedding sending $i$ to $a+i$.

## Sources

- Mathlib, [`Int.Icc_eq_finset_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/Interval.lean#L75 "Int.Icc_eq_finset_map").
