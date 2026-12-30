# A nonzero generalized Wronskian for monomials with distinct exponents

Let $K$ be a field of characteristic zero and $m,n\geq 1$. Choose pairwise distinct vectors $d_1,\ldots,d_n\in\mathbb N^m$ and nonzero scalars $c_1,\ldots,c_n\in K$. Put $M_j=c_j\prod_{i=1}^m x_i^{d_{ji}}$, where $d_{ji}$ is coordinate $i$ of $d_j$.

There exist multi-indices $\alpha^{(0)},\ldots,\alpha^{(n-1)}\in\mathbb N^m$ satisfying

$$
\sum_{i=1}^m\alpha^{(s)}_i\leq s\qquad (0\leq s<n)
$$

such that, for the ordinary mixed formal derivatives $\Delta_s=\prod_{i=1}^m\partial_{x_i}^{\alpha^{(s)}_i}$,

$$
\det\bigl(\Delta_s(M_j)\bigr)_{0\leq s<n,\;1\leq j\leq n}\ne 0
\qquad\text{in }K[[x_1,\ldots,x_m]].
$$

## Depends on

- [Generalized Wronskian for a choice of mixed partial derivatives](determinant-of-iterated-partials.md), with the identity in row zero.
- [Field theory reading route](../../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), under Prerequisites, for characteristic zero.

## Proof depends on

- [Factorial-weighted coefficient of an iterated partial derivative](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/factorial-smul-coeff-iterated-pderiv.md), for the falling factorials from differentiating $M_j$.
- [Formal linear form](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/linear-form.md) and [its coefficient at a variable](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/coeff-linear-form-single.md), for the generic forms $L_j=\sum_{i=1}^m d_{ji}t_i$ in indeterminates $t_1,\ldots,t_m$ over $K$.
- [Rows of successive powers](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/vandermonde-matrices/rows-of-successive-powers.md), for the Vandermonde matrix at the $L_j$. In Mathlib, `Matrix.det_vandermonde_ne_zero_iff` gives the nonvanishing criterion over an integral domain.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for multilinearity in the rows. The expansions of a power of a sum and of a natural number's power in falling factorials are `Finset.sum_pow_eq_sum_piAntidiag` and `Nat.pow_eq_sum_stirlingSecond_mul_descFactorial` in Mathlib.

## Expansion

Compare row $s$ of the transposed Vandermonde matrix, $(L_j^s)_{j=1}^n$, with the falling-factorial rows

$$
\left(\prod_{i=1}^m\prod_{r=0}^{\alpha_i-1}(d_{ji}-r)\right)_{j=1}^n,
\qquad \alpha\in\mathbb N^m,\quad \sum_{i=1}^m\alpha_i\leq s,
$$

where the differences are taken in $K$ and empty products are $1$. Separate the selection of one row for each $s$ with nonzero determinant from the transfer to the formal Wronskian. Account for zero entries when a differentiation order exceeds an exponent.

## Sources

- Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://doi.org/10.4169/000298910X515785), *The American Mathematical Monthly* **117** (2010), no. 8, 722–727. Monomial case of the proof of Theorem 3, [arXiv:1301.6598v1](https://arxiv.org/pdf/1301.6598v1), pp. 4–5, with the Vandermonde argument on p. 5 (not read; unverified).
