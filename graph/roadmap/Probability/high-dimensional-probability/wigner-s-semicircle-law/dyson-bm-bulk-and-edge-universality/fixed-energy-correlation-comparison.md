# Fixed-energy correlation comparison

Fix $\beta\in\{1,2\}$. For every $N\ge2$, let

$$
H^{(v)}=(N^{-1/2}v_{ij})_{i,j=1}^N,
\qquad
H^{(w)}=(N^{-1/2}w_{ij})_{i,j=1}^N
$$

be real symmetric for $\beta=1$ and complex Hermitian for $\beta=2$. For $x\in\{v,w\}$, write

$$
s_{ij}^{(x)}:=\frac1N\mathbb E|x_{ij}|^2.
$$

Assume that, for each $x\in\{v,w\}$, the upper-triangular entries are independent and centered and there are constants $c,C>0$ such that

$$
\sum_{i=1}^N s_{ij}^{(x)}=1,
\qquad
\frac{c}{N}\le s_{ij}^{(x)}\le\frac{C}{N}.
$$

In the complex case, assume that the real and imaginary parts of every off-diagonal entry have comparable variances and are either independent or jointly isotropic. Assume also that, for one fixed $q\ge10$,

$$
\sup_{N,i,j}\mathbb E|v_{ij}|^q+
\sup_{N,i,j}\mathbb E|w_{ij}|^q<\infty.
$$

Suppose that there is $\delta>0$ such that, for every $i,j$ and all nonnegative integers $a,b$ with $1\le a+b\le4$,

$$
\left|\mathbb E[(\operatorname{Re}v_{ij})^a(\operatorname{Im}v_{ij})^b]-\mathbb E[(\operatorname{Re}w_{ij})^a(\operatorname{Im}w_{ij})^b]\right|
\le N^{-\delta-2+(a+b)/2}.
$$

For real symmetric matrices take $b=0$. Let $p_{N,v}^{(k)}$ and $p_{N,w}^{(k)}$ be the $k$-point eigenvalue correlation functions. Then, for every integer $k\ge1$, every $\kappa\in(0,2)$, every compactly supported $O\in W^{2,\infty}(\mathbb R^k)$, and each fixed $E\in[-2+\kappa,2-\kappa]$,

$$
\lim_{N\to\infty}\int_{\mathbb R^k}O(\boldsymbol\alpha)\,\frac{p_{N,v}^{(k)}\!\left(E+\frac{\alpha_1}{N\rho_{\mathrm{sc}}(E)},\ldots,E+\frac{\alpha_k}{N\rho_{\mathrm{sc}}(E)}\right)-p_{N,w}^{(k)}\!\left(E+\frac{\alpha_1}{N\rho_{\mathrm{sc}}(E)},\ldots,E+\frac{\alpha_k}{N\rho_{\mathrm{sc}}(E)}\right)}{\rho_{\mathrm{sc}}(E)^k}\,d\boldsymbol\alpha=0.
$$

Correlation functions without densities are understood as correlation measures tested against $O$.

## Depends on

- [Fixed-energy bulk universality](fixed-energy-bulk-universality.md)

## Expansion

The source states Lemma 4.2 without a proof or a citation. The missing step is a fixed-energy Green-function comparison argument that first works at spectral resolution $\eta=N^{-1-\varepsilon}$ and then extracts the correlation-measure comparison (4.7). The existing graph page for Green-function comparison only compares $\operatorname{Im}m(z)$ and does not supply this extraction. Moreover, equation (4.7) is stated for each fixed $E$; a uniform-in-$E$ version or a separate equicontinuity argument is required by the main theorem's uniform conclusion.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, *Comm. Pure Appl. Math.* 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Definition 2.1, equation (2.1), Section 4, Lemma 4.2 and equations (4.6)–(4.7). The statement and locators were read in the authors' manuscript of 14 September 2015, posted at [cims.nyu.edu/~bourgade/papers/WignerDysonMehta.pdf](https://cims.nyu.edu/~bourgade/papers/WignerDysonMehta.pdf), whose numbering these locators follow; the relations were also checked in the TeX source of [arXiv:1407.5606v3](https://arxiv.org/abs/1407.5606v3). The published numbering was not checked. Equation (2.1) assumes one large fixed moment exponent, and the sentence following it states that $10$ suffices for the paper's purpose.
