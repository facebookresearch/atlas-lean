# A sharp lower bound for nonzero evaluations on a finite grid

Let $R$ be a commutative ring with identity and let $n\ge 1$. For each $i$, take a finite nonempty set $A_i\subset R$, put $a_i=|A_i|$, and choose an integer $1\le b_i\le a_i$. Assume that differences of distinct elements **within each** $A_i$ are non-zero-divisors in $R$: if $u,v\in A_i$ are distinct and $(u-v)r=0$, then $r=0$. The differences need not be units.

Let $f\in R[t_1,\ldots,t_n]$ be a nonzero polynomial of total degree $d$. Suppose its degree in $t_i$ is at most $a_i-b_i$ for every $i$. On the grid $A=A_1\times\cdots\times A_n$, the number of points where $f$ is nonzero satisfies

$$
\bigl|\{x\in A:f(x)\ne 0\}\bigr|
\;\ge\;\min\left\{\prod_{i=1}^{n}y_i:\ y_i\in\mathbb Z,\ b_i\le y_i\le a_i,\ \sum_{i=1}^{n}y_i=\sum_{i=1}^{n}a_i-d\right\}.
$$

Here $f\ne 0$ is a condition on the formal polynomial. The minimum is over integer tuples, not over the grid points.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Regular functions](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/regular-function.md), for multivariate formal polynomials, taking one output coordinate.
- [Evaluation of a regular function at a point](../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md), for evaluation by substituting a point.
- [Nonzero zero divisors](../../zero-divisor-graph/vertex.md), for the zero divisors excluded by the difference condition.
- [The product minimum with lower and upper bounds](prefilled-product-minimum.md)

## Proof depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for treating a polynomial as univariate in one coordinate.
- In §3.2 (v2, p. 8), division by a monic linear factor and cancellation of differences at the remaining roots bound the number of roots in one coordinate set, without assuming the whole ring is a domain.
- The induction in §3.2 applies the bound to the leading coefficient in the last variable and counts nonzero evaluations on the corresponding fibers. Lemma 2.4 (v2, p. 6) compares the restricted product minimum on those fibers with the minimum for the full grid.
- [Fixing the last entry bounds the product minimum](fixing-the-last-entry.md)
- [The root bound for a set with cancellable differences](root-bound-with-cancellable-differences.md)
- [Counting nonzero values on fibers with a nonzero leading coefficient](nonzero-values-on-leading-coefficient-fibers.md)

## Expansion


Use the prefilled product minimum and the fixed-last-entry comparison together with the univariate root bound and the leading-coefficient fiber count. To complete the induction, justify the comparison between the shorter-grid minimum at the leading coefficient’s actual degree and the one at the total-degree budget minus the last-variable degree, checking that the latter gives a feasible tuple sum (§§3.1–3.2, v2, pp. 7–8).

## Related results

- [Covering the cube minus a vertex by hyperplanes (Alon–Füredi)](../../../../Combinatorics/additive-combinatorics/combinatorial-nullstellensatz/le-card-of-covers.md)
- [Minimum distance of q-ary Reed-Muller codes](../../../../InformationTheory/error-correcting-codes/local-testing-and-decoding/reed-muller-codes-and-local-decoding/minimum-distance-of-q-ary-reed-muller-codes.md)
- [Combinatorial Nullstellensatz, Theorem 1.2](../../../../Combinatorics/additive-combinatorics/combinatorial-nullstellensatz/exists-eval-ne-zero.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [A nonzero top coefficient forces a nonzero shifted coefficient on the grid](https://github.com/facebookresearch/atlas-lean/blob/5c9784419f7b8de38ad50545c8421d8f6928be27/graph/roadmap/RingTheory/ideals-and-constructions/ideals-of-points-and-standard-monomials/vanishing-ideals-of-cartesian-multiset-grids/nonvanishing-shifted-coefficient.md)
- [A reduced polynomial vanishing on the whole field grid is zero](https://github.com/facebookresearch/atlas-lean/blob/6d0e3ebb925930101b05a8e2d927c6bbf73aa67d/graph/roadmap/FieldTheory/finite-fields/permutation-polynomials/polynomial-functions-over-finite-fields/vanishing-test.md)

## Sources

- Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt, [*On Zeros of a Polynomial in a Finite Grid*](https://doi.org/10.1017/S0963548317000566), *Combinatorics, Probability and Computing* 27 (2018), 310–333. Locators refer to [arXiv:1508.06020v2](https://arxiv.org/abs/1508.06020v2), the version read: §1.1, p. 2 (rings and differences); Theorem 1.2, p. 4; §2.1, pp. 5–6 (the minimum and Lemma 2.4); §§3.1–3.2, pp. 7–8.
