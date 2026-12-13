# Gaussian-divisible fixed-energy correlation estimate

Fix $\beta\in\{1,2\}$. Let $H_0=(h_{ij})$ be an $N\times N$ real symmetric ($\beta=1$) or complex Hermitian ($\beta=2$) random matrix whose upper-triangular entries are independent and centered. Assume that there are constants $c,C>0$ such that

$$
\sum_{i=1}^N\mathbb E|h_{ij}|^2=1,
\qquad
\frac{c}{N}\le\mathbb E|h_{ij}|^2\le\frac{C}{N}.
$$

In the complex case, assume that the real and imaginary parts of each off-diagonal entry have comparable variances and are either independent or jointly isotropic. Assume also that, for one fixed $q\ge10$,

$$
\sup_{N,i,j}\mathbb E|\sqrt N\,h_{ij}|^q<\infty.
$$

Let $G_N$ be an independent conventional GOE ($\beta=1$) or GUE ($\beta=2$) matrix, normalized by

$$
\mathbb E|(G_N)_{ij}|^2=\frac1N\quad(i\ne j),
\qquad
\mathbb E|(G_N)_{ii}|^2=\frac{2}{\beta N}.
$$

For $t\ge0$, set

$$
H_t=e^{-t/2}H_0+\sqrt{1-e^{-t}}\,G_N.
$$

Let $p_{N,t}^{(k)}$ be the $k$-point eigenvalue correlation function of $H_t$, and let $\rho_{k,\beta}$ be the [microscopic GOE/GUE bulk limit](goe-gue-microscopic-bulk-correlation-limits.md). Fix an integer $k\ge1$, $L>0$, $\kappa\in(0,2)$, and $O\in W^{2,\infty}(\mathbb R^k)$ supported in $[-L,L]^k$. There is $\tau_0=\tau_0(\kappa)>0$ such that, for every $0<\tau\le\tau_0$ and every sufficiently large $N$ depending on $\tau$ and $\kappa$, with $t=N^{-\tau}$ one has, uniformly for $E\in[-2+\kappa,2-\kappa]$,

$$
\left|\int_{\mathbb R^k}O(\boldsymbol v)\left[\frac{p_{N,t}^{(k)}\!\left(E+\frac{v_1}{N\rho_{\mathrm{sc}}(E)},\ldots,E+\frac{v_k}{N\rho_{\mathrm{sc}}(E)}\right)}{\rho_{\mathrm{sc}}(E)^k}-\rho_{k,\beta}(\boldsymbol v)\right]d\boldsymbol v\right|
\le C_{L,\kappa}\lVert O\rVert_{W^{2,\infty}}\sqrt\tau.
$$

Correlation functions without densities are understood as correlation measures tested against $O$.

## Depends on

- [Fixed-energy bulk universality](fixed-energy-bulk-universality.md)
- [GOE and GUE microscopic bulk correlation limits](goe-gue-microscopic-bulk-correlation-limits.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](gaussian-divisible-matrix-and-ou-flow.md)

## Proof depends on

- [Homogenization of coupled Dyson Brownian motion](dyson-bm-homogenization-and-fixed-energy-relaxation.md)
- [Optimal eigenvalue rigidity for generalized Wigner matrices](../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)

## Expansion

The [GOE and GUE microscopic bulk correlation limits](goe-gue-microscopic-bulk-correlation-limits.md) page remains marked for expansion until its GOE Pfaffian asymptotics are represented. The proof of Lemma 4.1 also still needs pages for the Fourier-support reduction and Gaussian calculation in Lemmas 4.4–4.10 and the mesoscopic linear-statistics central limit estimates of Theorem 5.4 and Lemma 5.6. The available optimal-rigidity dependency is stated under all-moment bounds, whereas this page assumes only one fixed $q\ge10$ moment; rigidity under that fixed-moment hypothesis still needs to be represented. These are the missing steps between Dyson-Brownian-motion homogenization and the displayed fixed-energy estimate.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, *Comm. Pure Appl. Math.* 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Definition 2.1, equation (2.1), Theorem 2.2, Section 4, equations (4.1)–(4.5), Lemma 4.1, Lemma 4.3, and Lemma 4.4. The statement and locators were read in the authors' manuscript of 14 September 2015, posted at [cims.nyu.edu/~bourgade/papers/WignerDysonMehta.pdf](https://cims.nyu.edu/~bourgade/papers/WignerDysonMehta.pdf), whose numbering these locators follow; the relations were also checked in the TeX source of [arXiv:1407.5606v3](https://arxiv.org/abs/1407.5606v3). The published numbering was not checked. Lemma 4.1 assumes Definition 2.1, which covers both symmetry classes, and equation (4.2) takes the Brownian matrix in the same class as $H_0$; equations (4.3)–(4.5) are written for the GOE.
