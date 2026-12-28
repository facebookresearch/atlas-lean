# Palindromes of one length modulo a divisor of the base

Let $b,d,q,r$ be integers with $b\ge2$, $d\ge1$, $q\ge1$, $q\mid b$ and $0\le r<q$. In the [block](palindrome-reciprocal-blocks.md) $P_{b,d}$ of positive $d$-digit base-$b$ palindromes, the count in residue class $r$ is

$$\#\{n\in P_{b,d}:n\equiv r\pmod q\}
=\begin{cases}
(b/q-1)b^{\lceil d/2\rceil-1},&r=0,\\
(b/q)b^{\lceil d/2\rceil-1},&r>0.
\end{cases}$$

The case $q=1$ gives $\#P_{b,d}=(b-1)b^{\lceil d/2\rceil-1}$, including $d=1$.

## Depends on

- [Palindromes and reciprocal sums by digit length](palindrome-reciprocal-blocks.md)
- [Palindromes in an arithmetic progression](../../../digits-numeration/repdigits-reverse-multiples/palindromes-in-arithmetic-progressions/palindrome-apcount.md)

## Proof depends on

- [Counting palindromes up to a bound](../../../digits-numeration/repdigits-reverse-multiples/palindromes-in-arithmetic-progressions/palindrome-count-closed-form.md)
- [Counts modulo a divisor of the base](../../../digits-numeration/repdigits-reverse-multiples/palindromes-in-arithmetic-progressions/palindrome-apcount-of-dvd-base.md)

## Sources

- Kritkhajohn Onphaeng, Tammatada Khemaratchatakumthorn, Phakhinkon Napp Phunphayap and Prapanpong Pongsriiam, [*Exact Formulas for the Number of Palindromes in Certain Arithmetic Progressions*](https://cs.uwaterloo.ca/journals/JIS/VOL27/Phunphayap/phun7.pdf), Journal of Integer Sequences 27 (2024), Article 24.4.8, proof of Theorem 7, Part 1, Cases 1.1 and 1.2 (length $t+1$).
