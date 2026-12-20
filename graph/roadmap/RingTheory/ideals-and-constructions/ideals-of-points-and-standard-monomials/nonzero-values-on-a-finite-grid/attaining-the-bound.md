# Products of coordinate factors attain the grid bound

Let $R$ be a nonzero commutative ring with identity. Let $A=\prod_{i=1}^n A_i$ with $n\ge 1$, where each $A_i\subset R$ is finite and nonempty and differences of distinct elements of $A_i$ are non-zero-divisors. Write $a_i=|A_i|$. Fix integers $1\le b_i\le a_i$ and $0\le d\le\sum_i(a_i-b_i)$.

Choose a tuple of integers $(y_1,\ldots,y_n)$ minimizing $\prod_i y_i$ subject to $b_i\le y_i\le a_i$ and $\sum_i y_i=\sum_i a_i-d$. From each $A_i$ choose a subset $S_i$ with $|S_i|=a_i-y_i$. Then the polynomial

$$F(t_1,\ldots,t_n)=\prod_{i=1}^n\ \prod_{s\in S_i}(t_i-s)$$

has total degree $d$, has degree $a_i-y_i\le a_i-b_i$ in $t_i$, and is nonzero at exactly $\prod_i y_i$ points of $A$. An empty product is $1$. Thus for each permitted total degree and set of individual degree caps, some polynomial attains the bound.

## Depends on

- [A sharp lower bound for nonzero evaluations on a finite grid](lower-bound.md)
- [Evaluation of a regular function at a point](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md), for evaluating the displayed coordinate factors.

## Proof depends on

- The construction in §3.3 (v2, p. 9) chooses $a_i-y_i$ elements in each coordinate. At a grid point with a selected coordinate one factor is zero; off those slices each factor is a difference of distinct elements in its coordinate set. Their product is a non-zero-divisor and hence nonzero in the nonzero ring.
- The points off the selected slices form a Cartesian product with $y_i$ remaining choices in coordinate $i$. The displayed product has a monomial of total degree $\sum_i(a_i-y_i)$ with coefficient $1$.

## Expansion

Formalize the equality construction for the generalized Alon–Füredi bound in Bishnoi–Clark–Potukuchi–Schmitt, §3.3 (v2, p. 9).

## Related results

- [Covering the cube minus a vertex by hyperplanes (Alon–Füredi)](../../../../Combinatorics/additive-combinatorics/combinatorial-nullstellensatz/le-card-of-covers.md)
- [Minimum distance of q-ary Reed-Muller codes](../../../../InformationTheory/error-correcting-codes/local-testing-and-decoding/reed-muller-codes-and-local-decoding/minimum-distance-of-q-ary-reed-muller-codes.md)

## Sources

- Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt, [*On Zeros of a Polynomial in a Finite Grid*](https://doi.org/10.1017/S0963548317000566), *Combinatorics, Probability and Computing* 27 (2018), 310–333. Locators refer to [arXiv:1508.06020v2](https://arxiv.org/abs/1508.06020v2), the version read: Theorem 1.2, p. 4, and §3.3, p. 9 (product construction, its degrees, count and empty-product convention).
