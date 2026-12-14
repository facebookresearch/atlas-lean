# Divisions do not help in computing quadratic forms over infinite fields

Let $K$ be an infinite field and let $F = \{F_1, \dots, F_k\}$ be quadratic forms $F_\kappa = \sum_{\mu, \nu = 1}^{N} t_{\kappa\mu\nu} x_\mu x_\nu$ in indeterminates $x_1, \dots, x_N$ over $K$. If $C^*_/(F) \le \ell$, then there are products

$$P_\lambda = \Big(\sum_{i=1}^{N} u_{\lambda i} x_i\Big)\Big(\sum_{i=1}^{N} v_{\lambda i} x_i\Big), \qquad 1 \le \lambda \le \ell,$$

with $u_{\lambda i}, v_{\lambda i} \in K$, such that every $F_\kappa$ lies in the $K$-linear span of $P_1, \dots, P_\ell$. In particular $C^*(F) = C^*_/(F)$.

Here $C^*_/(F)$ and $C^*(F)$ are the [multiplicative complexities](multiplicative-complexity-under-the-ostrowski-measure.md) of $F$ in $K(x_1, \dots, x_N)$ under the Ostrowski measure, with and without divisions; a computation of $F$ is one in which every $F_\kappa$ occurs.

## Depends on

- [Multiplicative complexity of rational functions (Ostrowski measure)](multiplicative-complexity-under-the-ostrowski-measure.md)

## Proof depends on

None.

## Proof sketch

Choose $\alpha \in K^N$ at which no divisor of an optimal computation vanishes (possible because $K$ is infinite) and substitute $x_i \mapsto x_i + \alpha_i$, so that every divisor has a nonzero constant term. The shift changes each $F_\kappa$ only by terms of degree at most one, which cost nothing to correct. Then substitute $x_i \mapsto x_i z$ and read every computed element as a power series in $z$. Only the coefficients up to $z^2$ matter, and those of degree $0$ and $1$ are free. For a product or a quotient, the coefficient of $z^2$ is obtained with one product of two linear forms plus free operations.

## Sources

- M. Bläser, "Fast matrix multiplication", *Theory of Computing Library, Graduate Surveys* 5 (2013), 1–60, doi:[10.4086/toc.gs.2013.005](https://doi.org/10.4086/toc.gs.2013.005), <https://theoryofcomputing.org/articles/gs005/gs005.pdf>: Section 4.1, "Vermeidung von Divisionen", Theorem 4.1 and its proof (credited to V. Strassen, "Vermeidung von Divisionen", *J. Reine Angew. Math.* 264 (1973), 184–202), with Example 2.7 (the Ostrowski measure, $C^*_/$ and $C^*$) and footnote 2 (the constants and indeterminates as inputs).
