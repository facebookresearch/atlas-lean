# The Zeckendorf bijection

Let $F_0=0$, $F_1=1$ and $F_{i+2}=F_{i+1}+F_i$. Natural numbers are in bijection with finite decreasing sequences of indices at least $2$ whose consecutive entries differ by at least $2$. From a positive number repeatedly subtract the largest Fibonacci term not exceeding the remainder, recording its index among the terms starting at $F_2$; zero gives the empty sequence. The inverse sends the sequence to the sum of its Fibonacci terms.

## Idea

Using $F_2$ rather than both copies of one removes an ambiguity at the start. Excluding adjacent indices prevents the replacement of $F_i+F_{i+1}$ by the single term $F_{i+2}$.

## Statements

- [Natural numbers as sums of nonconsecutive Fibonacci terms](natural-numbers-as-sums-of-nonconsecutive-fibona.md) — `Nat.zeckendorfEquiv`.
