# Empirical spectral distribution of a complex matrix

Let $n\ge 1$ be an integer and let $A\in\mathbb C^{n\times n}$. Write $\lambda_1,\ldots,\lambda_n\in\mathbb C$ for the roots of $\det(tI_n-A)$, counted with algebraic multiplicity, where $t$ is the polynomial variable and $I_n$ is the identity matrix. The **empirical spectral distribution** of $A$ is the Borel measure on $\mathbb C$ given by

$$
  \mu_A=\frac{1}{n}\sum_{j=1}^n\delta_{\lambda_j},
$$

where $\delta_w$ is the point mass at $w\in\mathbb C$.

## Sources

- Terence Tao and Van Vu, with an appendix by Manjunath Krishnapur, *Random matrices: Universality of ESDs and the circular law*, Ann. Probab. 38 (2010), 2023–2065 ([published article](https://doi.org/10.1214/10-AOP534); [arXiv manuscript, v5](https://arxiv.org/pdf/0807.4898v5)). Manuscript p. 2, the definition of $\mu_A$ preceding equation (1).

## Remarks

The source's claims beyond the statement above. Tao and Vu define $\mu_A$ by its values on quadrants, $\mu_A(s,t)=\frac1n\#\{1\le i\le n:\operatorname{Re}\lambda_i\le s,\ \operatorname{Im}\lambda_i\le t\}$ for $s,t\in\mathbb R$, and note that $\mu_A$ is a probability measure on $\mathbb C$ supported on finitely many points (Tao and Vu, manuscript p. 2).
