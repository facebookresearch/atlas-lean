# Bounds for palindrome reciprocal sums at each length

For an integer $b\ge2$, write $s_{b,d}$ for the [sum of reciprocals of positive $d$-digit base-$b$ palindromes](palindrome-reciprocal-blocks.md), with no leading zeros. Put

$$x_b=\sum_{m=1}^{b-1}\frac1m,\qquad y_b=\sum_{m=b}^{b^2-1}\frac1m,\qquad z_b=\sum_{m=b+1}^{b^2}\frac1m.$$

The first two sums are $s_{b,1}=x_b$ and $s_{b,2}=x_b/(b+1)$. For three digits,

$$\frac{y_b}{b}-\frac{x_b}{b^3}\le s_{b,3}\le\frac{y_b}{b}.$$

For every integer $d\ge4$,

$$\frac{z_b}{b^{\lfloor d/2\rfloor}}\le s_{b,d}\le\frac{y_b}{b^{\lfloor d/2\rfloor}}.$$

## Depends on

- [Palindromes and reciprocal sums by digit length](palindrome-reciprocal-blocks.md)

## Proof depends on

- [Palindromes of one length modulo a divisor of the base](palindrome-count-by-length.md)
- [Lower power threshold for digit length](digit-length-power-threshold.md)

## Sources

- Phakhinkon Phunphayap and Prapanpong Pongsriiam, [*Reciprocal Sum of Palindromes*](https://cs.uwaterloo.ca/journals/JIS/VOL22/Pongsriiam/pong32.pdf#page=2), Journal of Integer Sequences 22 (2019), Article 19.8.6, §2, notation on p. 2, Theorem 1 and its proof on pp. 3–4, and the first two lengths in the proof of Theorem 2 on p. 4.
