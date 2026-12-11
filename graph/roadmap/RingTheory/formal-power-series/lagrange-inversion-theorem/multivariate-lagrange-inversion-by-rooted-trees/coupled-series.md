# The coupled series in multivariate inversion

Take $d\ge1$ and $f_1,\ldots,f_d\in\mathbb C[[x_1,\ldots,x_d]]$ with $f_i(0)\ne0$ for every $i$. In new variables $t=(t_1,\ldots,t_d)$, a solution of the coupled system is a tuple $w(t)$ of formal series satisfying

$$w_i(t)=t_i f_i(w_1(t),\ldots,w_d(t))\qquad(1\le i\le d).$$

Each $w_i$ has zero constant coefficient, so substitution of the whole tuple into a formal series $g$ is defined. For a multi-index $n=(n_1,\ldots,n_d)$, write $[t^n]$ for extraction of the coefficient of $t_1^{n_1}\cdots t_d^{n_d}$. The notation $f(x)^n$ means $\prod_{j=1}^d f_j(x)^{n_j}$, not the power of a single series.

## Depends on

- [Coefficient of the exponential in a given degree](../../exponential-of-multivariate-formal-power-series/coeff-exp-of-constant-coeff-zero-degree.md), for multi-index coefficients, total degree, and the constant coefficient.
- [Adic evaluation of a power series](../../power-series-quotients-and-subrings/power-series-coordinates-on-a-tower-with-prescri/adic-eval.md), for evaluating a multivariate formal series at a tuple.
- [The variables span the kernel of the constant coefficient map](../../ideals-of-multivariate-power-series-rings/span-range-x-eq-ker-constant-coeff.md)

## Proof depends on

None; this is a definition.

## Expansion

Use the ideal of series with zero constant term for formal substitution. Multiplication by $t_i$ puts the $i$th component of the right-hand side in this ideal. A construction must treat all $d$ substitutions simultaneously.

## Sources

- E. A. Bender and L. B. Richmond, [*A Multivariate Lagrange Inversion Formula for Asymptotic Calculations*](https://mathweb.ucsd.edu/~ebender/reprints/99.pdf), *Electronic Journal of Combinatorics* 5 (1998), R33, §1, p. 2, multi-index conventions and the system in Theorems 1 and 2.
