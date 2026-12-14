# Gaussian-divisible fixed-energy correlation estimate

Fix $\beta\in\{1,2\}$. For every $N\ge2$, let $H_{0,N}=(h_{ij}^{(N)})$ be an $N\times N$ real symmetric ($\beta=1$) or complex Hermitian ($\beta=2$) random matrix whose upper-triangular entries are independent and centered. Assume that there are constants $c,C>0$, independent of $N,i,j$, such that

$$
\sum_{i=1}^N\mathbb E|h_{ij}^{(N)}|^2=1,
\qquad
\frac{c}{N}\le\mathbb E|h_{ij}^{(N)}|^2\le\frac{C}{N}.
$$

In the complex case, assume that there are constants $c_0,C_0>0$, independent of $N,i,j$, such that, for every $i\ne j$,

$$
c_0\operatorname{Var}(\operatorname{Im}h_{ij}^{(N)})
\le \operatorname{Var}(\operatorname{Re}h_{ij}^{(N)})
\le C_0\operatorname{Var}(\operatorname{Im}h_{ij}^{(N)}),
$$

and that the real and imaginary parts are either independent or jointly isotropic. Assume also that, for one fixed $q\ge10$,

$$
\sup_{N,i,j}\mathbb E|\sqrt N\,h_{ij}^{(N)}|^q<\infty.
$$

Let $G_N$ be an independent conventional GOE ($\beta=1$) or GUE ($\beta=2$) matrix, normalized by

$$
\mathbb E|(G_N)_{ij}|^2=\frac1N\quad(i\ne j),
\qquad
\mathbb E|(G_N)_{ii}|^2=\frac{2}{\beta N}.
$$

For $t\ge0$, set

$$
H_{t,N}=e^{-t/2}H_{0,N}+\sqrt{1-e^{-t}}\,G_N.
$$

Let $p_{N,t}^{(k)}$ be the probability-normalized $k$-point eigenvalue correlation measure of $H_{t,N}$, and let $\rho_{k,\beta}$ be the [microscopic GOE/GUE bulk limit](goe-gue-microscopic-bulk-correlation-limits.md). Fix an integer $k\ge1$, $L>0$, $\kappa\in(0,2)$, and $O\in W^{2,\infty}(\mathbb R^k)$ supported in $[-L,L]^k$. There is $\tau_0=\tau_0(\kappa)>0$ such that, for every $0<\tau\le\tau_0$ and every sufficiently large $N$ depending on $\tau$ and $\kappa$, with $t=N^{-\tau}$ one has, uniformly for $E\in[-2+\kappa,2-\kappa]$,

$$
\left|
N^k\int_{\mathbb R^k}
O\!\left(N\rho_{\mathrm{sc}}(E)(u_1-E,\ldots,u_k-E)\right)
p_{N,t}^{(k)}(d\boldsymbol u)
-
\int_{\mathbb R^k}O(\boldsymbol v)\rho_{k,\beta}(\boldsymbol v)\,d\boldsymbol v
\right|
\le C_{L,\kappa}\lVert O\rVert_{W^{2,\infty}}\sqrt\tau.
$$

## Depends on

- [Fixed-energy bulk universality](fixed-energy-bulk-universality.md)
- [GOE and GUE microscopic bulk correlation limits](goe-gue-microscopic-bulk-correlation-limits.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](gaussian-divisible-matrix-and-ou-flow.md)

## Proof depends on

- [Homogenization of coupled Dyson Brownian motion](dyson-bm-homogenization-and-fixed-energy-relaxation.md)
- [Optimal eigenvalue rigidity for generalized Wigner matrices](../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)

## Expansion

The [GOE and GUE microscopic bulk correlation limits](goe-gue-microscopic-bulk-correlation-limits.md) page remains marked for expansion until its GOE matrix-kernel asymptotics are represented. The proof of Lemma 4.1 also still needs pages for the Fourier-support reduction and Gaussian calculation in Lemmas 4.4–4.10 and the mesoscopic linear-statistics central limit estimates of Theorem 5.4 and Lemma 5.6. The available optimal-rigidity dependency is stated under all-moment bounds, whereas this page assumes only one fixed $q\ge10$ moment; rigidity under that fixed-moment hypothesis still needs to be represented. These are the missing steps between Dyson-Brownian-motion homogenization and the displayed fixed-energy estimate.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, *Comm. Pure Appl. Math.* 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624); exact locators in [arXiv:1407.5606v3](https://arxiv.org/abs/1407.5606v3), Definition 2.1, equation (2.1), Theorem 2.2, Section 4, equations (4.1)–(4.5), Lemmas 4.1, 4.3–4.5 and 4.7–4.10, Corollary 4.6, equation (4.11), Theorem 5.4 and Lemma 5.6. Lemma 4.1 assumes Definition 2.1, which covers both symmetry classes, and equation (4.2) takes the Brownian matrix in the same class as $H_0$; equations (4.3)–(4.5) are written for the GOE.
