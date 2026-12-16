# Standard smooth algebra

Let $R$ be a [ring](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md). Given integers $n \geq c \geq 0$ and
$f_1, \ldots, f_c$ in the [polynomial ring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md) $R[x_1, \ldots, x_n]$ we say
$$
R[x_1, \ldots, x_n]/(f_1, \ldots, f_c)
$$
is a *standard smooth algebra over $R$* if the polynomial
$$
g =
\det
\left(
\begin{matrix}
\partial f_1/\partial x_1 &
\partial f_2/\partial x_1 &
\ldots &
\partial f_c/\partial x_1 \\
\partial f_1/\partial x_2 &
\partial f_2/\partial x_2 &
\ldots &
\partial f_c/\partial x_2 \\
\ldots & \ldots & \ldots & \ldots \\
\partial f_1/\partial x_c &
\partial f_2/\partial x_c &
\ldots &
\partial f_c/\partial x_c
\end{matrix}
\right)
$$
maps to an invertible element in $R[x_1, \ldots, x_n]/(f_1, \ldots, f_c)$. Here $\partial/\partial x_i$ is the formal partial derivative, the $R$-linear map with $\partial(x_1^{a_1}\cdots x_n^{a_n})/\partial x_i=a_ix_1^{a_1}\cdots x_i^{a_i-1}\cdots x_n^{a_n}$ (and $0$ when $a_i=0$), and the determinant of a $c\times c$ matrix $(m_{jk})$ over a commutative ring is $\sum_{\sigma}\operatorname{sgn}(\sigma)\prod_{j=1}^cm_{j\sigma(j)}$, the sum running over the permutations $\sigma$ of $\{1,\ldots,c\}$.
We say an $R$-algebra $S$ is *standard smooth* or that
the ring map $R \to S$ is *standard smooth* if there exist
$n \geq c \geq 0$ and $f_1, \ldots, f_c \in R[x_1, \ldots, x_n]$
such that $R[x_1, \ldots, x_n]/(f_1, \ldots, f_c)$ is a standard smooth
algebra over $R$ and $S$ is isomorphic to
$R[x_1, \ldots, x_n]/(f_1, \ldots, f_c)$ as an $R$-algebra.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Multivariate polynomials over a commutative semiring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Proof depends on

None.

## Expansion


## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.137, Definition 10.137.1, <https://stacks.math.columbia.edu/tag/00T6>.
