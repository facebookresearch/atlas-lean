# Empirical spectral distribution of a complex matrix

Let $n\ge 1$ be an integer and let $A\in\mathbb C^{n\times n}$. Write $\lambda_1,\ldots,\lambda_n\in\mathbb C$ for the roots of $\det(tI_n-A)$, counted with algebraic multiplicity, where $t$ is the polynomial variable and $I_n$ is the identity matrix. The **empirical spectral distribution** of $A$ is the Borel probability measure on $\mathbb C$ given by

$$
  \mu_A=\frac{1}{n}\sum_{j=1}^n\delta_{\lambda_j},
$$

where $\delta_w$ is the point mass at $w\in\mathbb C$. Equivalently, for $s,t\in\mathbb R$,

$$
  \mu_A(\{w\in\mathbb C:\operatorname{Re}w\le s,\ \operatorname{Im}w\le t\})
  =\frac{1}{n}\#\{j\in\{1,\ldots,n\}:\operatorname{Re}\lambda_j\le s,\ \operatorname{Im}\lambda_j\le t\}.
$$

No diagonalizability is required. For Hermitian $A$, this is the pushforward of the [real empirical spectral measure](../empirical-spectral-measure-herm.md) under the inclusion of $\mathbb R$ into $\mathbb C$.

## Sources

- Terence Tao and Van Vu, with an appendix by Manjunath Krishnapur, *Random matrices: Universality of ESDs and the circular law*, Ann. Probab. 38 (2010), 2023–2065 ([published article](https://doi.org/10.1214/10-AOP534); [arXiv manuscript](https://arxiv.org/pdf/0807.4898)). Manuscript p. 2, the definition of $\mu_A$ preceding equation (1).

## Remarks

The page and equation numbers above refer to the arXiv preprint of the published article.
