# Rank of bilinear forms is at most twice their multiplicative complexity

Let $K$ be an infinite field and let $F = \{f_1, \dots, f_k\}$ be bilinear forms $f_\kappa = \sum_{\mu, \nu} t_{\kappa\mu\nu} x_\mu y_\nu$ in indeterminates $x_1, \dots, x_M$ and $y_1, \dots, y_N$ over $K$. Then

$$C^*_/(F) \le R(F) \le 2\, C^*_/(F).$$

Here $C^*_/(F)$ is the least cost of a computation of $F$ under the Ostrowski measure. Such a computation is a sequence $w_1, \dots, w_m$ of elements of the rational function field $K(x_1, \dots, x_M, y_1, \dots, y_N)$, each of which is an indeterminate, a constant of $K$, a scalar multiple $\lambda w_j$ ($\lambda \in K$) of an earlier element, or $w_j \mathbin{\mathrm{op}} w_l$ for earlier elements and $\mathrm{op} \in \{+, -, \cdot, /\}$, with division only by nonzero elements. Every $f_\kappa$ must occur in the sequence. Each product and each quotient costs $1$, and every other step costs $0$. $R(F)$ is the rank of $F$: the least $\ell$ such that $F$ lies in the linear span of $\ell$ products $\big(\sum_\mu u_{\lambda\mu} x_\mu\big)\big(\sum_\nu v_{\lambda\nu} y_\nu\big)$. Equivalently, it is the [tensor rank](tensor-rank.md) of the coefficient tensor $(t_{\kappa\mu\nu})$, which is unchanged when the three factors of the tensor are permuted.

## Depends on

- [Tensor rank](tensor-rank.md)

## Proof depends on

- [Divisions do not help in computing quadratic forms over infinite fields](strassen-elimination-of-divisions.md)

## Proof sketch

Over an infinite field, an optimal computation of quadratic forms can be replaced by one of the same cost that uses only products of linear forms ([Strassen's elimination of divisions](strassen-elimination-of-divisions.md)). Each such product, split into its $x$ and $y$ parts, contributes the two bilinear products $u(x) v'(y)$ and $u'(x) v(y)$ to $F$, since the terms $x_i x_j$ and $y_i y_j$ must cancel. The first inequality holds because a bilinear product costs one multiplication.

## Sources

- M. Bläser, "Fast matrix multiplication", *Theory of Computing Library, Graduate Surveys* 5 (2013), 1–60, doi:[10.4086/toc.gs.2013.005](https://doi.org/10.4086/toc.gs.2013.005), <https://theoryofcomputing.org/articles/gs005/gs005.pdf>: Section 2 (Definition 2.4, Example 2.7, the Ostrowski measure, and the model of computation over the field of rational functions with "the constants from $K$ and the indeterminates" as inputs, footnote 2), Theorem 4.1 with its hypothesis $\# K = \infty$ (elimination of divisions), Definition 4.4 and the following discussion (the rank of bilinear forms equals the rank of their tensor), Lemma 5.3 (invariance under permutation) and Theorem 4.7 with its proof ($C^*_/(F) \le R(F) \le 2\, C^*_/(F)$; the proof starts from the products of linear forms given by Theorem 4.1).
