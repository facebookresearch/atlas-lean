# The determinant formula for coupled implicit series

Let $g,f_1,\ldots,f_d$ be formal power series over $\mathbb C$ in $d\ge1$ variables, with $f_j(0)\ne0$ for every $j$. There is a unique tuple of formal series satisfying $w_i=t_i f_i(w)$ for all $i$. For a vector $n$ of nonnegative integers its coefficients under substitution satisfy

$$[t^n]g(w(t))=[x^n]\left(g(x)\prod_{j=1}^d f_j(x)^{n_j}\;\det\!\left(\delta_{ij}-\frac{x_i}{f_j(x)}\frac{\partial f_j}{\partial x_i}(x)\right)_{1\le i,j\le d}\right).$$

Thus in row $i$, column $j$, it is the $j$th series that is differentiated in the $i$th variable and used as the denominator. Each such denominator is a unit. This formula has no factor $1/n_i$.

## Depends on

- [The coupled series in multivariate inversion](coupled-series.md)
- [Iterated partial derivative of a multivariate power series](../../partial-derivatives-of-multivariate-power-series/iterated-pderiv.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [The coupled series in multivariate inversion](coupled-series.md)
- [Adic evaluation of a power series](../../power-series-quotients-and-subrings/power-series-coordinates-on-a-tower-with-prescri/adic-eval.md)

## Expansion

A good expansion links:

- A page stating that the coupled system $w_i=t_if_i(w)$ has exactly one solution among tuples of formal series with zero constant coefficient.
- A page stating that a complex formal power series with nonzero constant coefficient is invertible.
- A page stating that substituting the tuple $\bigl(x_1/f_1(x),\ldots,x_d/f_d(x)\bigr)$ into $w$ gives back $(x_1,\ldots,x_d)$.
- A page defining the formal Laurent series $\mathbb C[[x_1,\ldots,x_d]][x_1^{-1},\ldots,x_d^{-1}]$ and their residue, the coefficient of $x_1^{-1}\cdots x_d^{-1}$, and stating that the residue of a partial derivative is zero.
- A page stating that, for $\tau_j=x_ju_j(x)$ with each $u_j$ a unit power series and $J=\det(\partial\tau_i/\partial x_j)$, the residue of $\tau_1^{m_1}\cdots\tau_d^{m_d}J$ is $1$ when $m=(-1,\ldots,-1)$ and $0$ for every other $m\in\mathbb Z^d$.

## Sources

- Classical determinantal inversion formula, in the form stated here and with its conventions, recalled without proof in E. A. Bender and L. B. Richmond, [*A Multivariate Lagrange Inversion Formula for Asymptotic Calculations*](https://mathweb.ucsd.edu/~ebender/reprints/99.pdf), *Electronic Journal of Combinatorics* 5 (1998), R33, §1, Theorem 1, equation (1), p. 2. The main result is derived here.
