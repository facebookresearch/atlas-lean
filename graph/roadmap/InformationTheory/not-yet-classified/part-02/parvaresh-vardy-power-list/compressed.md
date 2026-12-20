# Compressed interpolant

Let $E$ be a polynomial over a field. Encode each exponent
vector $b$ of length $m$ with entries below $h$ by $\sum_i b_i h^i$. Use that position in a
univariate polynomial over $F[Y]/(E)$ for the residue of the interpolant coefficient $A_b$.
Thus $A$ specifies exactly the terms $A_b(Y)\prod_i Z_i^{b_i}$, including zero coefficients.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2.3, proof of Theorem 5.22, pp. 146–147; forms Q* by substituting successive powers of Z modulo E; here the bounded exponent box is encoded explicitly by base-h positions.
