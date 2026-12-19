# Confinement hypotheses for the Leblé–Serfaty empirical-field principle

Let $d\ge 1$. In the logarithmic cases ($d=1,2$), take $g(x)=-\log|x|$ and set $s=0$ in scaling exponents. In the power-law cases take $g(x)=|x|^{-s}$ with $0<s<d$ and $s\ge d-2$. This includes $s=d-2$ for $d\ge3$. Fix an inverse temperature $\beta>0$ and a potential $V:\mathbb R^d\to(-\infty,+\infty]$. A compact set has positive $g$-capacity if it supports a probability measure of finite $g$-interaction energy; an arbitrary set has positive capacity if it contains such a compact set. Write $\mu_V$ for the equilibrium probability measure minimizing $\iint g(x-y)\,d\mu(x)d\mu(y)+\int V\,d\mu$, and $\Sigma$ for its support.

The confinement hypotheses used for tagged empirical-field large deviations are:

1. **(H1):** $V$ is lower semicontinuous and bounded below, and $\{V<\infty\}$ has positive $g$-capacity.
2. **(H2):** $V(x)/2-\log|x|\to+\infty$ as $|x|\to\infty$ in the logarithmic cases, and $V(x)\to+\infty$ in the power-law cases. The equilibrium measure is unique and has compact support under (H1)–(H2).
3. **(H3):** $\mu_V$ has a density, also written $\mu_V(x)$, of class $C^{0,\kappa}(\Sigma)$ for some $0<\kappa\le1$.
4. **(H4):** The boundary of the positivity set $\{\mu_V>0\}$ has finitely many connected components $\Gamma_j$, each a $C^1$ submanifold of dimension at most $d-1$. On some neighborhood of each $\Gamma_j$ in $\Sigma$, for some $\alpha_j\ge0$ the density is bounded above and below by positive constant multiples of $\operatorname{dist}(x,\Gamma_j)^{\alpha_j}$, and has the regularity $C^{0,\min(\alpha_j,1)}$ of (2.2). If $\alpha_j\ge1$, its gradient there is bounded in magnitude by a constant times $\operatorname{dist}(x,\Gamma_j)^{\alpha_j-1}$.
5. **(H5):** For all sufficiently large $N$, the integral over $\mathbb R^d$ of the indicated function is finite: $\exp(-\beta N(V(x)/2-\log|x|))$ in the logarithmic cases, and $\exp(-\beta N^{1-s/d}V(x)/2)$ in the power-law cases.

## Depends on

- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)

## Proof depends on

- None.

## Sources

- T. Leblé and S. Serfaty, *Large deviation principle for empirical fields of log and Riesz gases*, Invent. Math. **210** (2017), 645–757, [DOI 10.1007/s00222-017-0738-0](https://doi.org/10.1007/s00222-017-0738-0), read in the [authors’ final version, arXiv:1502.02970v3](https://arxiv.org/pdf/1502.02970v3), §§1.1–1.2 and 2.1 (pp. 2, 10–11), equations (1.3) and (2.1)–(2.3).
