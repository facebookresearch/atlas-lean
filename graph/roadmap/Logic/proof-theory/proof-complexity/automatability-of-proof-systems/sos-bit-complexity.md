# Exponential bit length for degree-two certificates in the repeated-squaring example

For $n\ge1$, let (K) consist of the equations $x_i^2=x_i$ and $2x_i y_i=y_i$ for $1\le i\le n$, $y_i^2=y_{i+1}$ for $1\le i<n$, and $y_n^2=0$. Add the box constraints $1-x_i^2\ge0$ and $1-y_i^2\ge0$ for every $i$. The $2n$ variables are real; (K) does not impose $y_i^2=y_i$. Set $p_n=\sum_{i=1}^n x_i-2y_1$.

**Theorem (O’Donnell, Theorem 1).** There is a degree-two sum-of-squares proof of $p_n\ge0$. Yet even for the weaker bound $p_n\ge-1/100$, the minimum bit complexity of a degree-two proof is $\Theta(2^n)$ as $n$ grows. Coefficients are written explicitly in binary, not as circuits for computing them. This concerns the least size needed, not an upper bound on every proof or the time to find one.

## Depends on

- [Sum-of-squares certificates for equations and inequalities](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md). At degree two the squared polynomials are affine and multipliers of the quadratic constraints are constant.

## Proof depends on

- [Degree-two certificate for the repeated-squaring example](repeated-squaring-degree-two-certificate.md)
- [Degree-two certificates for the repeated-squaring example need exponentially many bits](repeated-squaring-degree-two-lower-bound.md)

## Sources

- R. O’Donnell, [“SOS is not obviously automatizable, even approximately”](https://doi.org/10.4230/LIPIcs.ITCS.2017.59), ITCS 2017, §2, system (K) and the explicit proof, pp. 59:3–4; §§2.1–2.2, inequalities (7)–(8) and Theorem 1, pp. 59:5–6.
