# Degree-two certificates for the repeated-squaring example need exponentially many bits

For $n\ge1$, let (K) consist of the equations $x_i^2=x_i$ and $2x_iy_i=y_i$ for $1\le i\le n$, $y_i^2=y_{i+1}$ for $1\le i<n$, and $y_n^2=0$, in $2n$ real variables, with the box constraints $1-x_i^2\ge0$ and $1-y_i^2\ge0$ for every $i$, and let $p_n=\sum_{i=1}^n x_i-2y_1$ (the system of the [repeated-squaring example](sos-bit-complexity.md)).

Consider the degree-two [sum-of-squares certificates](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md) of $p_n\ge-1/100$ from (K): identities expressing $p_n+1/100$ as a finite sum of squares of affine forms, plus nonnegative constant multiples of the box constraints, plus constant multiples of the equations of (K), all with rational coefficients. Write such a certificate by listing the coefficients of its affine forms and its multipliers in binary, each rational number as a reduced fraction.

**Lemma (O’Donnell).** There is a constant $c>0$ such that for every $n\ge1$ every degree-two certificate of $p_n\ge-1/100$ from (K) takes at least $c\,2^n$ bits to write.

## Depends on

- [Sum-of-squares certificate of nonnegativity](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md)

## Sources

- R. O’Donnell, [“SOS is not obviously automatizable, even approximately”](https://doi.org/10.4230/LIPIcs.ITCS.2017.59), ITCS 2017, §§2.1–2.2, inequalities (7)–(8) and Theorem 1, pp. 59:5–6 (not read; unverified).
