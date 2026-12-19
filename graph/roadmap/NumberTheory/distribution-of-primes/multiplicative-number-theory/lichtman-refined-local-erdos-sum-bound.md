# Lichtman's refined local Erdős-sum bound above a prime-factor cutoff

**Lemma (Lichtman, Section 4.1, equation (25) via Proposition 4.2, p. 13).** For every $\varepsilon>0$ there is a real cutoff $y>1$ such that the following holds for every primitive set $A$ of integers greater than $1$. Let $n>1$ be an integer not in $A$ with largest prime factor $P(n)>y$. Let $L_n$ consist of the multiples $nb$ with $b\ge 1$ whose multiplier $b$ has no prime factor below $P(n)$, and let $d(L_n)$ be its natural density. With $f(S)=\sum_{a\in S}1/(a\log a)$ and $\gamma$ the Euler–Mascheroni constant,

$$
f(A\cap L_n)\le \left(e^\gamma\frac{\pi}{4}+\varepsilon\right)d(L_n).
$$

The cutoff depends on $\varepsilon$, not on $A$ or $n$.

## Depends on

- [Primitive set in a commutative monoid](../../additive-number-theory/primitive-sets-and-multiplicative-conditions/primitive-sets/is-primitive.md)
- [Erdős primitive-set sum $f(A)$ and prime-factor partition](erdos-primitive-set-sum.md)
- [Disjointness of Lichtman's $L$-multiples for primitive sets](lichtman-l-multiples-disjoint.md)

## Sources

- J. D. Lichtman, *A proof of the Erdős primitive set conjecture*, [Forum of Mathematics, Pi 11 (2023), e18, 1–21](https://doi.org/10.1017/fmp.2023.16), Section 1.2, equation (5), p. 4; Section 4.1, equation (25) via Proposition 4.2, p. 13.
