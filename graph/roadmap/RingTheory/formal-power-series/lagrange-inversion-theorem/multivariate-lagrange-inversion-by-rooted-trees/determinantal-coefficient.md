# The determinant formula for coupled implicit series

Let $g,f_1,\ldots,f_d$ be formal power series over $\mathbb C$ in $d\ge1$ variables, with $f_j(0)\ne0$ for every $j$. There is a unique tuple of formal series satisfying $w_i=t_i f_i(w)$ for all $i$. For a vector $n$ of nonnegative integers its coefficients under substitution satisfy

$$[t^n]g(w(t))=[x^n]\left(g(x)\prod_{j=1}^d f_j(x)^{n_j}\;\det\!\left(\delta_{ij}-\frac{x_i}{f_j(x)}\frac{\partial f_j}{\partial x_i}(x)\right)_{1\le i,j\le d}\right).$$

Thus in row $i$, column $j$, it is the $j$th series that is differentiated in the $i$th variable and used as the denominator. Each such denominator is a unit. This formula has no factor $1/n_i$.

## Depends on

- [The coupled series in multivariate inversion](coupled-series.md)
- [Iterated partial derivative of a multivariate power series](../../partial-derivatives-of-multivariate-power-series/iterated-pderiv.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [The coupled series in multivariate inversion](coupled-series.md), for simultaneous substitution at a tuple of zero constant term.
- [Adic evaluation of a power series](../../power-series-quotients-and-subrings/power-series-coordinates-on-a-tower-with-prescri/adic-eval.md), for evaluation in the complete formal-series target, not for the determinant identity.

## Expansion

For existence and uniqueness, compute the coefficients of all $w_i$ by total degree: because of the factor $t_i$, the coefficients of degree $m$ on the right use only coefficients of the tuple of degrees below $m$. Also record the unit criterion used to form the determinant entries: a complex formal series with nonzero constant coefficient is invertible. Sections 1–2 recall (1) without proving its coefficient identity. A proof of that part still needs a simultaneous change-of-variables argument or an equivalent independent derivation; for example, the substitution $t_j=x_j/f_j(x)$ has the logarithmic Jacobian displayed in (1). The Leibniz rule for expanding an already given determinant does not establish that change of variables.

## Sources

- Classical determinantal inversion formula recalled in E. A. Bender and L. B. Richmond, [*A Multivariate Lagrange Inversion Formula for Asymptotic Calculations*](https://mathweb.ucsd.edu/~ebender/reprints/99.pdf), *Electronic Journal of Combinatorics* 5 (1998), R33, §1, Theorem 1, equation (1), p. 2.
