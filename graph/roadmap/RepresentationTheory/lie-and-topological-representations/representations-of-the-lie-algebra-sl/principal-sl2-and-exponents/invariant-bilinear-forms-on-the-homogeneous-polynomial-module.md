# Invariant bilinear forms on the homogeneous polynomial module

Let $n \ge 0$ and let $V_n$ be the [homogeneous polynomial module](../finite-dimensional-modules/homogeneous-polynomial-module.md) of degree $n$, with basis $u_i = x^{n-i}y^i$
($0 \le i \le n$). A bilinear form $B$ on $V_n$ is [*invariant*](../../../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/semisimple-lie-algebras/bilinear-forms-invariant-under-a-lie-ring-action/statement.md) if
$B(Xv, w) + B(v, Xw) = 0$ for all $v, w \in V_n$ and all $X \in \mathfrak{sl}_2$, equivalently for $X = E, F, H$.

**Theorem.** The invariant bilinear forms on $V_n$ form a one-dimensional space, spanned by the form $B_n$ with

$$B_n(u_i, u_j) = \begin{cases} (-1)^i \binom{n}{i}^{-1} & \text{if } i + j = n, \\ 0 & \text{otherwise.} \end{cases}$$

The form $B_n$ is nondegenerate and satisfies $B_n(w, v) = (-1)^n B_n(v, w)$: it is symmetric when $n$ is even and alternating when $n$ is odd. So every nonzero
invariant bilinear form on $V_n$ is nondegenerate, symmetric for even $n$ and alternating for odd $n$.

## Expansion

- Formalize the statement.

## Depends on

- [The homogeneous polynomial module $V_n$](../finite-dimensional-modules/homogeneous-polynomial-module.md)
- [Bilinear forms invariant under a Lie ring action](../../../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/semisimple-lie-algebras/bilinear-forms-invariant-under-a-lie-ring-action/statement.md)

## Proof depends on

- [An equality test on a basis](../../../../LinearAlgebra/bilinear-and-quadratic-forms/bilinear-forms-are-determined-on-pairs-of-basis/an-equality-test-on-a-basis.md), for uniqueness of a bilinear form with given values $B(u_i,u_j)$.
- [The recursive factorial function](../../../../Combinatorics/elementary-enumeration/factorials-and-factorial-powers/the-recursive-factorial-function.md), for solving the recursion as a ratio of factorials.
- [Binomial coefficients at complementary indices](../../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/sparse-coefficient-bounds-from-mahler-measure/binomial-coefficients-at-complementary-indices.md), for $\binom n{n-i}=\binom ni$ in the symmetry.
- [A representation of the complex Lie algebra $\mathfrak{sl}_2$ in three operators](../finite-dimensional-modules/the-three-operators.md), for $E,F,H$ as the operators representing a basis $e,f,h$ of $\mathfrak{sl}_2$, so that invariance under these three implies invariance under all of $\mathfrak{sl}_2$ by linearity.
- The monomials $x^{n-i}y^i$ form a basis of the homogeneous polynomials of degree $n$, and the partial derivatives of a monomial are $\partial_x(x^ay^b)=ax^{a-1}y^b$ and $\partial_y(x^ay^b)=bx^ay^{b-1}$, with products of monomials adding exponents (plain text; Mathlib, `MvPolynomial.pderiv_monomial`, `MvPolynomial.monomial_mul_monomial`).
- A bilinear form with prescribed values on pairs of basis vectors exists (plain text; Mathlib, `Matrix.toBilin`), binomial coefficients $\binom ni$ with $0\le i\le n$ are positive (plain text; Mathlib, `Nat.choose_pos`), $\binom ni\,i!\,(n-i)!=n!$ (plain text; Mathlib, `Nat.choose_mul_factorial_mul_factorial`), and a skew-symmetric form over $\mathbb C$ is alternating (plain text).

## Sources

The linked pages give the module $V_n$ and the definition of an invariant form. The result is derived here.
