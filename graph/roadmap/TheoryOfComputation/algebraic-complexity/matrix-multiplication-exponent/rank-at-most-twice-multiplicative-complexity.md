# Rank of bilinear forms is at most twice their multiplicative complexity

Let $K$ be an infinite field and let $F = \{f_1, \dots, f_k\}$ be bilinear forms $f_\kappa = \sum_{\mu, \nu} t_{\kappa\mu\nu} x_\mu y_\nu$ in indeterminates $x_1, \dots, x_M$ and $y_1, \dots, y_N$ over $K$. Then

$$C^*_/(F) \le R(F) \le 2\, C^*_/(F).$$

Here $C^*_/(F)$ is the [multiplicative complexity](multiplicative-complexity-under-the-ostrowski-measure.md) of $F$ in $K(x_1, \dots, x_M, y_1, \dots, y_N)$ under the Ostrowski measure. $R(F)$ is the rank of $F$: the least $\ell$ such that $F$ lies in the linear span of $\ell$ products $\big(\sum_\mu u_{\lambda\mu} x_\mu\big)\big(\sum_\nu v_{\lambda\nu} y_\nu\big)$. Equivalently, it is the [tensor rank](tensor-rank.md) of the coefficient tensor $(t_{\kappa\mu\nu})$.

## Depends on

- [Multiplicative complexity of rational functions (Ostrowski measure)](multiplicative-complexity-under-the-ostrowski-measure.md)
- [Tensor rank](tensor-rank.md)

## Proof depends on

- [Divisions do not help in computing quadratic forms over infinite fields](strassen-elimination-of-divisions.md)

## Proof sketch

Read $F$ as quadratic forms in $x_1, \dots, x_M, y_1, \dots, y_N$. Over an infinite field, [Strassen's elimination of divisions](strassen-elimination-of-divisions.md) gives $\ell = C^*_/(F)$ products $P_\lambda = (u_\lambda(x) + v_\lambda(y))(u'_\lambda(x) + v'_\lambda(y))$ of linear forms whose span contains $F$. Taking the $x$-$y$ bilinear part of each identity $f_\kappa = \sum_\lambda c_{\kappa\lambda} P_\lambda$, since the terms $x_i x_j$ and $y_i y_j$ must cancel, puts $f_\kappa$ in the span of the $2\ell$ products $u_\lambda(x) v'_\lambda(y)$ and $u'_\lambda(x) v_\lambda(y)$. The first inequality holds because a bilinear product costs one multiplication.

## Sources

- M. Bläser, "Fast matrix multiplication", *Theory of Computing Library, Graduate Surveys* 5 (2013), 1–60, doi:[10.4086/toc.gs.2013.005](https://doi.org/10.4086/toc.gs.2013.005), <https://theoryofcomputing.org/articles/gs005/gs005.pdf>: Section 2 (Definition 2.4, Example 2.7, the Ostrowski measure, and the model of computation over the field of rational functions with "the constants from $K$ and the indeterminates" as inputs, footnote 2), Theorem 4.1 with its hypothesis $\# K = \infty$ (elimination of divisions), Definition 4.4 and the following discussion (the rank of bilinear forms equals the rank of their tensor) and Theorem 4.7 with its proof ($C^*_/(F) \le R(F) \le 2\, C^*_/(F)$; the proof starts from the products of linear forms given by Theorem 4.1).
