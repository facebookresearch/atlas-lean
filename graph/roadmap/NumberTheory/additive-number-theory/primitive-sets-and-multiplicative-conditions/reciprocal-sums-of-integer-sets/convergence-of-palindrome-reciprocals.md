# Convergence of the reciprocal sum of palindromes in a fixed base

Fix an integer $b\ge2$. Let $\mathcal P_b$ be the positive integers with a palindromic base-$b$ digit list and no leading zeros. Let $s_{b,d}$ be the [reciprocal sum for length $d$](palindrome-reciprocal-blocks.md). The two series below converge and have the same sum:

$$\sum_{n\in\mathcal P_b}\frac1n=\sum_{d=1}^{\infty}s_{b,d}<\infty.$$

Each integer is counted once, including the one-digit palindromes but not $0$. The base is the same for every term.

## Depends on

- [Palindromes and reciprocal sums by digit length](palindrome-reciprocal-blocks.md)

## Proof depends on

- [Summability of a nonnegative family by blocks](nonnegative-summability-by-blocks.md)
- [Geometric majorant for the palindrome tail](palindrome-geometric-tail.md)

## Sources

- Phakhinkon Phunphayap and Prapanpong Pongsriiam, [*Reciprocal Sum of Palindromes*](https://cs.uwaterloo.ca/journals/JIS/VOL22/Pongsriiam/pong32.pdf#page=1), Journal of Integer Sequences 22 (2019), Article 19.8.6, §1, pp. 1–2, and the decomposition by length in the proof of Theorem 2, p. 4.
