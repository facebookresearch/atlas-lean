# Recursion on a nonnegative rational using pairs of naturals

Let $C(q)$ be a family of sorts indexed by nonnegative rationals (each sort may be a type or a proposition). Suppose for every pair of natural numbers $m,n$ a value in $C(m/n)$ is given, forming the quotient in the nonnegative rationals and setting division by zero to zero. For a nonnegative rational $q$, the recursor produces a value in $C(q)$ by using its natural numerator and positive denominator and identifying their fraction with $q$.

## Sources

- Mathlib, [`NNRat.rec`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/NNRat/Lemmas.lean#L62 "NNRat.rec").
