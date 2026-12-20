# The Fibonacci polynomial of a row of weights

Let $N$ be a nonnegative integer and $w_1,\ldots,w_N$ indeterminates. The Fibonacci polynomial used in the affine rank-two expansion is

$$
F_N(w_1,\ldots,w_N)=\sum_D\prod_{k\in D}w_k\in\mathbb Z[w_1,\ldots,w_N],
$$

where $D$ ranges over subsets of $\{1,\ldots,N\}$ containing no two consecutive positions. Include the empty subset with product $1$. In particular the empty row has $F_0=1$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md) over $\mathbb Z$.
- [Power set of a subset of a fixed set](../../../../SetTheory/sets-functions-relations/power-set.md) for the family from which the subsets are selected.
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md) with one term per allowed subset.

## Sources

- Andrei Zelevinsky, [*Semicanonical basis generators of the cluster algebra of type $A_1^{(1)}$*](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v14i1n4/pdf), [*Electronic Journal of Combinatorics* **14** (2007), no. 1, N4](https://doi.org/10.37236/1005), §2, (3) and the empty row immediately after it, p. 2. Zelevinsky cites Caldero and Zelevinsky, Remark 5.7, and Fomin and Zelevinsky, Example 2.15, there.
