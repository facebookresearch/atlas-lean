# Degrees of the coordinate-factor product

Let $R$ be a nonzero commutative ring with identity. Let $A=\prod_{i=1}^n A_i$, $n\ge1$, be a grid of finite nonempty subsets of $R$ satisfying Condition (D): within each $A_i$ the differences of distinct elements are non-zero-divisors. Put $a_i=|A_i|$. Take integers $1\le b_i\le a_i$ and $0\le d\le\sum_i(a_i-b_i)$. Let $b_i\le y_i\le a_i$ be integers with $\sum_i y_i=\sum_i a_i-d$, and choose $S_i\subseteq A_i$ of size $a_i-y_i$. In $R[t_1,\ldots,t_n]$ put

$$
F=\prod_{i=1}^n\prod_{s\in S_i}(t_i-s),
$$

with empty products equal to $1$. Then

$$
\deg F=d,\qquad \deg_{t_i} F=a_i-y_i\le a_i-b_i\quad(1\le i\le n).
$$

## Depends on

- [Commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Condition (D) on a finite grid](condition-d.md)

## Proof depends on

- [A total degree bound for a finite product](../../../../Algebra/polynomials/total-degree-of-a-product.md)
- [A degree bound in one variable for a finite product](../../../../Algebra/polynomials/degree-in-one-variable-of-a-product.md)
- [Shifting a coefficient by multiplication by a variable](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/coefficient-shift-by-a-variable.md)

## Expansion

Index the factors by the pairs $(i,s)$ with $s\in S_i$. For a partial product track the coefficient whose exponents count the factors so far in each coordinate. Show it stays $1$ when a factor is appended: the constant part cannot contribute in total degree one above the previous bound. Use this coefficient to obtain both lower bounds without assuming the ring is a domain.

## Sources

- Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt, [*On zeros of a polynomial in a finite grid*](https://arxiv.org/pdf/1508.06020v2), arXiv:1508.06020v2, §1.1, p. 2, and §3.3, p. 9, the two degree equalities for an arbitrary admissible distribution and footnote 2. The [v2 listing](https://arxiv.org/abs/1508.06020v2) dated 12 June 2017 reports acceptance for *Combinatorics, Probability and Computing* (listing read 19 December 2026).
