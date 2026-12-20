# The least factor of a binary numeral

For a natural number $n$ represented in binary, the trial-division algorithm returns its smallest prime factor if $n\geq2$. The output for $0$ is $2$, and the output for $1$ is $1$. For a positive even input it returns $2$. For an odd input greater than one it tests odd divisors beginning with $3$; if the square of the next candidate exceeds $n$, it returns $n$ itself.

Source: Mathlib, [`Num.minFac`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Num/Prime.lean#L112 "Num.minFac").
