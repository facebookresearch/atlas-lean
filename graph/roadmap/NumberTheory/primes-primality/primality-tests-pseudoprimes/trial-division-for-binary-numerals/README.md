# Trial division for binary numerals

For a natural number $n$ represented in binary, the trial-division algorithm returns its smallest prime factor if $n\geq2$. The output for $0$ is $2$, and the output for $1$ is $1$. For a positive even input it returns $2$. For an odd input greater than one it tests odd divisors beginning with $3$; if the square of the next candidate exceeds $n$, it returns $n$ itself.

## Idea

If $n=ab$ with $1<a\leq b$, then $a^2\leq n$. Thus an odd composite number has an odd prime divisor no larger than its square root. For $49$ the candidate $7$ must still be tested: the stopping inequality is strict. For $47$, passing $3$ and $5$ suffices because $7^2>47$.

## Statements

- [The least factor of a binary numeral](the-least-factor-of-a-binary-numeral.md) — `Num.minFac`.

## In Mathlib

- [`Num.minFac_to_nat`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Num/Prime.lean#L117 "Num.minFac_to_nat") — interpreting the returned binary numeral as a natural number gives the ordinary least-factor function.
- [`PosNum.minFac`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Num/Prime.lean#L61 "PosNum.minFac") — the positive-input procedure handles the parity split.
