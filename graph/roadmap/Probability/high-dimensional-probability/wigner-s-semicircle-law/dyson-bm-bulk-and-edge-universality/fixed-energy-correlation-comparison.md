# Fixed-energy correlation comparison

Fix a symmetry class $\beta\in\{1,2\}$. For every $N\ge2$, let

$$
H^{(v)}=(N^{-1/2}v_{ij})_{i,j=1}^N,
\qquad
H^{(w)}=(N^{-1/2}w_{ij})_{i,j=1}^N
$$

be two generalized Wigner matrices of symmetry class $\beta$. For each matrix, the upper-triangular entries are independent and centered; their variances are column-normalized and uniformly comparable to $N^{-1}$; and, in the complex case, the real and imaginary parts of every off-diagonal entry have comparable variances and are either independent or jointly isotropic. Assume also that, for one fixed $p\ge10$,

$$
\sup_{N,i,j}\mathbb{E}|v_{ij}|^p+\sup_{N,i,j}\mathbb{E}|w_{ij}|^p<\infty.
$$

This fixed-$p$ condition is weaker than the all-moments hypothesis on the linked general generalized-Wigner page. Suppose that there is $\delta>0$ such that, for every $i,j$ and all nonnegative integers $a,b$ with $1\le a+b\le4$,

$$
\left|\mathbb E[(\operatorname{Re}v_{ij})^a(\operatorname{Im}v_{ij})^b]-\mathbb E[(\operatorname{Re}w_{ij})^a(\operatorname{Im}w_{ij})^b]\right|
\le N^{-\delta-2+(a+b)/2}.
$$

For real symmetric matrices take $b=0$. Let $p_{N,v}^{(k)}$ and $p_{N,w}^{(k)}$ be the $k$-point eigenvalue correlation functions of the two matrices. Then, for every integer $k\ge1$, every $\kappa\in(0,2)$, every compactly supported $O\in W^{2,\infty}(\mathbb R^k)$, and every $E\in[-2+\kappa,2-\kappa]$, where

$$
\lVert O\rVert_{W^{2,\infty}}
:=\sum_{\substack{\boldsymbol a\in\mathbb N^k\\ |\boldsymbol a|\le2}}
\lVert\partial^{\boldsymbol a}O\rVert_\infty,
$$

$$
\lim_{N\to\infty}\int_{\mathbb R^k}O(\boldsymbol\alpha)\,\frac{p_{N,v}^{(k)}\!\left(E+\frac{\alpha_1}{N\rho_{\mathrm{sc}}(E)},\ldots,E+\frac{\alpha_k}{N\rho_{\mathrm{sc}}(E)}\right)-p_{N,w}^{(k)}\!\left(E+\frac{\alpha_1}{N\rho_{\mathrm{sc}}(E)},\ldots,E+\frac{\alpha_k}{N\rho_{\mathrm{sc}}(E)}\right)}{\rho_{\mathrm{sc}}(E)^k}\,d\boldsymbol\alpha=0.
$$

Correlation functions without densities are understood as correlation measures tested against $O$.

## Depends on

- [Fixed-energy bulk universality](fixed-energy-bulk-universality.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Expansion

The source states Lemma 4.2 without a proof or a citation. The missing step is a fixed-energy Green-function comparison argument that first works at spectral resolution $\eta=N^{-1-\varepsilon}$ and then extracts the correlation-measure comparison (4.7). The existing graph page for Green-function comparison only compares $\operatorname{Im}m(z)$ and does not supply this extraction, so this page remains marked for expansion until that result is sourced and stated.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, *Comm. Pure Appl. Math.* 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Section 4, Lemma 4.2 and equations (4.6)–(4.7). Read in the [authors' manuscript](https://cims.nyu.edu/~bourgade/papers/WignerDysonMehta.pdf) (2015-09-14, the later version than arXiv v3), whose numbering these locators follow; the published numbering and text were not checked.
