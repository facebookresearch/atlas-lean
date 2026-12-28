# Low-degree certificates of the Boolean block system have large coefficients

**Theorem (Raghavendra–Weitz).** Let $r=\tfrac14-Y_1$ be the objective of the [Boolean block system](boolean-block-repeated-squaring-system.md) with $n$ blocks, in $N=2n^2$ variables. It has a [sum-of-squares certificate of nonnegativity](../../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md) of degree two. But there are absolute constants $c,c'>0$ such that for all sufficiently large $n$ and every integer $d$ with $2\le d\le c\sqrt N$, every certificate of degree at most $d$ of $r\ge0$ from the equations of the system contains a coefficient of absolute value at least

$$
N^{-d}\,2^{2^{c'\sqrt N}} .
$$

The coefficients are those of the polynomials in the certificate in the usual monomial basis; the bound is on their magnitude, not on the length of an encoding.

## Remarks

**The source's claims beyond the statement above.** Raghavendra and Weitz, Theorem 2, p. 80:3, print the range as $d\le\sqrt N$ and the lower bound as $\Omega(N^{-d}2^{\exp(\sqrt N)})$, without naming constants (not read; unverified).

## Depends on

- [Boolean block system for repeated squaring](boolean-block-repeated-squaring-system.md)
- [Sum-of-squares certificate of nonnegativity](../../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md)

## Proof depends on

- [Degree-two certificate for the Boolean block system](degree-two-certificate-for-the-block-system.md)
- [Product of knapsack pseudo-expectations on the block system](product-of-knapsack-pseudo-expectations.md)

## Sources

- [Raghavendra and Weitz, *On the Bit Complexity of Sum-of-Squares Proofs*](https://doi.org/10.4230/LIPIcs.ICALP.2017.80), ICALP 2017, article 80, Theorem 2, p. 80:3, and its proof in §5.2, p. 80:11 (not read; unverified).
