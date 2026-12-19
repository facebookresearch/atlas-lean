# Products of coordinate factors attain the grid bound

Let $R$ be a nonzero commutative ring with identity. Let $A=\prod_{i=1}^n A_i$ with $n\ge 1$, where each $A_i\subset R$ is finite and nonempty and differences of distinct elements of $A_i$ are non-zero-divisors. Write $a_i=|A_i|$. Fix integers $1\le b_i\le a_i$ and $0\le d\le\sum_i(a_i-b_i)$.

Choose a tuple of integers $(y_1,\ldots,y_n)$ minimizing $\prod_i y_i$ subject to $b_i\le y_i\le a_i$ and $\sum_i y_i=\sum_i a_i-d$. From each $A_i$ choose a subset $S_i$ with $|S_i|=a_i-y_i$. Then the polynomial

$$F(t_1,\ldots,t_n)=\prod_{i=1}^n\ \prod_{s\in S_i}(t_i-s)$$

has total degree $d$, has degree $a_i-y_i\le a_i-b_i$ in $t_i$, and is nonzero at exactly $\prod_i y_i$ points of $A$. An empty product is $1$. Thus for each permitted total degree and set of individual degree caps, some polynomial attains the bound.

## Depends on

- [Commutative ring with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Condition (D) on a finite grid](condition-d.md)
- [Evaluation of a regular function at a point](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md)

## Proof depends on

- [A function on a nonempty finite set attains its maximum](../../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/exists-max-image.md), applied with the order on the product values reversed to attain the minimum on the finite nonempty set of admissible tuples.
- [Choosing a subset of a prescribed size](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/subset-of-a-given-size.md)
- [Degrees of the coordinate-factor product](degrees-of-coordinate-factors.md)
- [Nonzero evaluations of the coordinate-factor product](count-outside-selected-slices.md)

## Expansion

Construct an admissible tuple by distributing the prescribed sum above the lower limits within the capacities $a_i-b_i$. Establish attainment of the product minimum on the finite nonempty set of tuples. Apply the two product calculations to a minimizing tuple, including $d=0$ and the opposite endpoint $d=\sum_i(a_i-b_i)$.

## Related results

- [A sharp lower bound for nonzero evaluations on a finite grid](lower-bound.md)
- [Covering the cube minus a vertex by hyperplanes (Alon–Füredi)](../../../../Combinatorics/additive-combinatorics/combinatorial-nullstellensatz/le-card-of-covers.md)
- [Minimum distance of q-ary Reed-Muller codes](../../../../InformationTheory/error-correcting-codes/local-testing-and-decoding/reed-muller-codes-and-local-decoding/minimum-distance-of-q-ary-reed-muller-codes.md)

## Sources

- Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt, [*On zeros of a polynomial in a finite grid*](https://arxiv.org/pdf/1508.06020v2), arXiv:1508.06020v2, §1.1, p. 2, for the grid and differences; Theorem 1.2, p. 4, and §2.1, p. 5, for the lower bound and restricted product minimum; §3.1, p. 7, and §3.3 with footnote 2, p. 9, for the range, construction and attainment. The [v2 listing](https://arxiv.org/abs/1508.06020v2) dated 12 June 2017 reports acceptance for *Combinatorics, Probability and Computing* (listing read 19 December 2026).
- Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt, [*On Zeros of a Polynomial in a Finite Grid*](https://doi.org/10.1017/S0963548317000566), *Combinatorics, Probability and Computing* **27** (2018), 310–333 (not read; unverified).
