# Renegar's complexity of the first-order theory of the reals

Sentences of the first-order theory of the reals with a fixed number of quantifier blocks can be decided with a number of arithmetic operations singly exponential in the product of the block sizes, and the existential case singly exponential in the number of variables.

**Theorem (Renegar, 1992).** Consider sentences $Q_1 \bar x^{(1)} \cdots Q_\omega \bar x^{(\omega)} \, P$ of the first-order theory of $(\mathbb R, +, \cdot, <, 0, 1)$ with $\omega \ge 1$ alternating quantifier blocks, block $k$ containing $n_k \ge 1$ variables, where $P$ is a Boolean combination of $m$ polynomial inequalities of degree at most $d \ge 2$ with integer coefficients of bit length at most $L$. (i) For $\omega = 1$ (one block of $n$ existential quantifiers, or, by complementation, of $n$ universal ones) the truth of such a sentence can be decided using $(m d)^{O(n)}$ arithmetic operations on integers of bit length $L (m d)^{O(n)}$ (Part I). (ii) In general it can be decided using $(m d)^{2^{O(\omega)} \prod_k n_k}$ arithmetic operations on integers of bit length $L (m d)^{2^{O(\omega)} \prod_k n_k}$, by an algorithm that parallelizes so that for each fixed $\omega$ the problem is in $\mathrm{PSPACE}$ (Part II). The exponent involves the product $\prod_k n_k$, which for fixed $\omega$ and $n = \sum_k n_k$ variables is at most $(n/\omega)^\omega$; so for fixed $\omega$ the number of operations is singly exponential in $n^\omega$, and singly exponential in $n$ for $\omega = 1$. (A sentence without quantifiers is decided by direct evaluation.)

## Expansion

The algorithm eliminates quantifier blocks from the innermost outward. For each block it computes, by the critical-point method and perturbation of the defining polynomials, a set of sample points meeting every connected component of every realizable sign condition, parametrized by the outer variables through univariate representations; the number of sample points for block $k$ is $(md)^{O(n_k)}$ raised to the degree growth caused by the inner blocks, which multiplies the block sizes in the exponent. Sign determination at these points uses Thom encodings and subresultant computations. Quantifier elimination proper is treated separately in Part III.

Key unstated prerequisites needed before this node is ready for formalization:

- The critical-point method and sample points for sign conditions
- Univariate representations parametrized by outer variables
- Parallel algorithms and polynomial space for a fixed number of blocks

## Depends on

- [Quantifier elimination over the reals](../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/qe.md)

## Proof depends on

None.

## Sources

- J. Renegar, "On the computational complexity and geometry of the first-order theory of the reals. Part I", Journal of Symbolic Computation 13(3) (1992), 255–299, [doi:10.1016/S0747-7171(10)80003-3](https://doi.org/10.1016/S0747-7171%2810%2980003-3) (decision bound for the existential theory).
- J. Renegar, "On the computational complexity and geometry of the first-order theory of the reals. Part II", Journal of Symbolic Computation 13(3) (1992), 301–327, [doi:10.1016/S0747-7171(10)80004-5](https://doi.org/10.1016/S0747-7171%2810%2980004-5) (the general decision problem and its sequential and parallel bounds).
