# Geometric majorant for the palindrome tail

For integers $b\ge2$ and $\ell\ge2$, put $y_b=\sum_{m=b}^{b^2-1}1/m$ and $z_b=\sum_{m=b+1}^{b^2}1/m$. Write $s_{b,d}$ for the [reciprocal sum over the positive $d$-digit palindromes](palindrome-reciprocal-blocks.md) in base $b$. The following tails converge and satisfy

$$\begin{aligned}
\frac{2z_b}{(b-1)b^{\ell-1}}
&=\sum_{d=2\ell}^{\infty}\frac{z_b}{b^{\lfloor d/2\rfloor}}\\
&\le\sum_{d=2\ell}^{\infty}s_{b,d}\\
&\le\sum_{d=2\ell}^{\infty}\frac{y_b}{b^{\lfloor d/2\rfloor}}
=\frac{2y_b}{(b-1)b^{\ell-1}}.
\end{aligned}$$

## Depends on

- [Palindromes and reciprocal sums by digit length](palindrome-reciprocal-blocks.md)

## Proof depends on

- [Bounds for palindrome reciprocal sums at each length](palindrome-reciprocal-block-estimates.md)
- [Geometric series with real ratio of absolute value below one](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Sources

- Phakhinkon Phunphayap and Prapanpong Pongsriiam, [*Reciprocal Sum of Palindromes*](https://cs.uwaterloo.ca/journals/JIS/VOL22/Pongsriiam/pong32.pdf#page=4), Journal of Integer Sequences 22 (2019), Article 19.8.6, §2, proof of Theorem 2, p. 4, the two comparisons for the tail starting at $2\ell$.
