# Nonzero evaluations of the coordinate-factor product

Let $R$ be a nonzero commutative ring with identity. Let $A=\prod_{i=1}^n A_i$, $n\ge1$, be a grid of finite nonempty subsets of $R$ satisfying Condition (D): within each $A_i$ the differences of distinct elements are non-zero-divisors. Put $a_i=|A_i|$. Take integers $1\le b_i\le a_i$ and $0\le d\le\sum_i(a_i-b_i)$. Let $b_i\le y_i\le a_i$ be integers with $\sum_i y_i=\sum_i a_i-d$, and choose $S_i\subseteq A_i$ of size $a_i-y_i$. In $R[t_1,\ldots,t_n]$ put

$$
F=\prod_{i=1}^n\prod_{s\in S_i}(t_i-s),
$$

with empty products equal to $1$. The number of nonzero values counted by their grid points is

$$
\bigl|\{u\in A:F(u)\ne0\}\bigr|=\prod_{i=1}^n y_i.
$$

## Depends on

- [Commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Condition (D) on a finite grid](condition-d.md)
- [Evaluation of a regular function at a point](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md)

## Proof depends on

- [Evaluation of a finite product of multivariate polynomials](../../../../Algebra/polynomials/evaluation-of-a-product.md)
- [A finite product of non-zero-divisors](../../../../Algebra/divisibility-and-gcd/product-of-non-zero-divisors.md)
- [Cardinality after removing a finite subset](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/cardinality-after-removing-a-subset.md), for $|A_i\setminus S_i|=a_i-|S_i|=y_i$ before multiplying the cardinalities.
- [Counting tuples with local restrictions](../../../../NumberTheory/arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers/power-free-integers/counting-locally-restricted-tuples.md)

## Sources

- Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt, [*On zeros of a polynomial in a finite grid*](https://arxiv.org/pdf/1508.06020v2), arXiv:1508.06020v2, §1.1, p. 2, for the evaluation set and difference condition; §3.3, p. 9, for the count for any admissible distribution and footnote 2. The [v2 listing](https://arxiv.org/abs/1508.06020v2) dated 12 June 2017 reports acceptance for *Combinatorics, Probability and Computing* (listing read 19 December 2026).
