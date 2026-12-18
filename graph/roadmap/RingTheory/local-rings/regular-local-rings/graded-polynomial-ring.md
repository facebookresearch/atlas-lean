# Polynomial ring graded by total degree

Let $R$ be a [commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) and let $d \ge 0$ be an integer. The polynomial ring $R[X_1, \ldots, X_d]$ in $d$ variables consists of the finite sums $\sum_e a_e X_1^{e_1} \cdots X_d^{e_d}$ of monomials with coefficients $a_e \in R$ and exponents $e_1, \ldots, e_d \ge 0$; two monomials multiply by adding exponents, and sums multiply term by term. For $n \ge 0$, its degree-$n$ part $R[X_1, \ldots, X_d]_n$ consists of the sums of monomials of total degree $e_1 + \cdots + e_d = n$ with coefficients in $R$, the homogeneous polynomials of degree $n$. These parts give a decomposition

$$
R[X_1, \ldots, X_d] = \bigoplus_{n \ge 0} R[X_1, \ldots, X_d]_n
$$

with $R[X_1, \ldots, X_d]_m \, R[X_1, \ldots, X_d]_n \subseteq R[X_1, \ldots, X_d]_{m+n}$ for all $m, n \ge 0$, which makes $R[X_1, \ldots, X_d]$ a [graded ring](graded-rings-and-modules.md): the polynomial ring graded by total degree. Each variable $X_i$ is homogeneous of degree $1$, and the degree-$0$ part is $R$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Graded rings, graded modules, and homogeneous elements](graded-rings-and-modules.md)

## Proof depends on

None.

## Sources

- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [MvPolynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Basic.lean#L79 "MvPolynomial"), [MvPolynomial.homogeneousSubmodule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Homogeneous.lean#L87 "MvPolynomial.homogeneousSubmodule"), [MvPolynomial.gradedAlgebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Homogeneous.lean#L636 "MvPolynomial.gradedAlgebra").
- The Stacks Project, version a04446e (28 July 2026), Section 10.58 (Noetherian graded rings), Example 10.58.9, tag 00K2, which uses this grading without defining it, <https://stacks.math.columbia.edu/tag/00K2>.
