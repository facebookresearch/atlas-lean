# Positivity of matrix moments

The ordinary moments are the traces $\operatorname{tr}(A^n)$. Over a free polynomial ring, the order of the letters in each word records the order of a matrix product. Over a commutative polynomial ring, the undecidability result instead concerns generalized moments $\operatorname{tr}(A^n M)$ with a fixed weight $M$.

- [Moments of a square matrix over a ring](moments-of-a-square-matrix.md)
- [The moment membership problem](moment-membership-problem.md)

## Noncommuting variables: words record products

- [Word coefficients of the moments of a linear matrix polynomial](word-coefficients-of-linear-matrix-moments.md)
- [Extracting a word coefficient by matrix evaluation](extracting-a-word-coefficient.md)
- [Free Pólya theorem for coefficientwise nonnegativity](free-polya-theorem.md)
- [Coefficientwise positivity of all free polynomial matrix moments is undecidable](undecidability-of-free-polynomial-moment-positivity.md)

## Commuting variables: ordered powers record exponents

The reduction first encodes a zero matrix product by a negative weighted trace: the trace tests a sum of squares of the entries of the product, with a scalar term of sign $1$ or $-1$. A block upper triangular matrix then encodes the exponents of the ordered powers in the exponents of a commutative monomial.

- [Hadamard products of integer rational word series are rational](hadamard-product-of-integer-rational-word-series.md)
- [Mortality of ordered powers of integer matrices](mortality-of-ordered-matrix-powers.md)
- [Detecting a negative weighted trace of ordered matrix powers](negative-weighted-trace-of-ordered-matrix-powers.md)
- [Coefficientwise positivity of generalized moments over commutative polynomials](undecidability-of-generalized-commutative-polynomial-moments.md)

## Sources

- G. De les Coves, J. Graf, A. Klingler and T. Netzer, [*Positive moments forever: Undecidable and decidable cases*](https://doi.org/10.1016/j.laa.2025.05.015), Linear Algebra and its Applications 722 (2025), 255–275; [arXiv:2404.15053v2](https://arxiv.org/abs/2404.15053v2), §§2 and 4. Remark 21 gives the consequence for positivity of linear recurrence sequences over commutative polynomial rings. The paper treats decidable orthogonal and unitary cases in §3.2 and asks in §5 whether positivity of all ordinary moments is decidable over $\mathbb Q$.
