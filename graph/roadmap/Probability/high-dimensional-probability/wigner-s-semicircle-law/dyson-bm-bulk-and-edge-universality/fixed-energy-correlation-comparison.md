# Fixed-energy correlation comparison

Fix a symmetry class $\beta\in\{1,2\}$. For every $N\ge2$, let

$$
H^{(v)}=(N^{-1/2}v_{ij})_{i,j=1}^N,
\qquad
H^{(w)}=(N^{-1/2}w_{ij})_{i,j=1}^N
$$

be two generalized Wigner matrices of symmetry class $\beta$ satisfying the finite high-moment condition of [the fixed-energy universality theorem](generalized-wigner-fixed-energy-bulk-universality.md). Suppose that there is $\delta>0$ such that, for every $i,j$ and all nonnegative integers $a,b$ with $1\le a+b\le4$,

$$
\left|\mathbb E[(\operatorname{Re}v_{ij})^a(\operatorname{Im}v_{ij})^b]-\mathbb E[(\operatorname{Re}w_{ij})^a(\operatorname{Im}w_{ij})^b]\right|
\le N^{-\delta-2+(a+b)/2}.
$$

For real symmetric matrices take $b=0$. Let $p_{N,v}^{(k)}$ and $p_{N,w}^{(k)}$ be the $k$-point eigenvalue correlation functions of the two matrices. Then, for every integer $k\ge1$, every $\kappa\in(0,2)$, every continuous compactly supported $O:\mathbb R^k\to\mathbb R$, and every $E\in[-2+\kappa,2-\kappa]$,

$$
\lim_{N\to\infty}\int_{\mathbb R^k}O(\boldsymbol\alpha)\,\frac{p_{N,v}^{(k)}\!\left(E+\frac{\alpha_1}{N\rho_{\mathrm{sc}}(E)},\ldots,E+\frac{\alpha_k}{N\rho_{\mathrm{sc}}(E)}\right)-p_{N,w}^{(k)}\!\left(E+\frac{\alpha_1}{N\rho_{\mathrm{sc}}(E)},\ldots,E+\frac{\alpha_k}{N\rho_{\mathrm{sc}}(E)}\right)}{\rho_{\mathrm{sc}}(E)^k}\,d\boldsymbol\alpha=0.
$$

Correlation functions without densities are understood as correlation measures tested against $O$.

## Depends on

- [Fixed-energy bulk universality](fixed-energy-bulk-universality.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Green function comparison theorem for Wigner matrices](green-function-comparison-theorem.md)

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, *Comm. Pure Appl. Math.* 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Section 4, Lemma 4.2 and equations (4.6)–(4.7). Read in the [authors' manuscript](https://cims.nyu.edu/~bourgade/papers/WignerDysonMehta.pdf) (2015-09-14, the later version than arXiv v3), whose numbering these locators follow; the published numbering and text were not checked.
