# Gaussian-divisible fixed-energy correlation estimate

Let $H_0$ be an $N\times N$ real symmetric generalized Wigner matrix satisfying the moment condition of [the fixed-energy universality theorem](generalized-wigner-fixed-energy-bulk-universality.md), and let $G_N$ be an independent GOE matrix. For $t\ge0$, set

$$
H_t=e^{-t/2}H_0+\sqrt{1-e^{-t}}\,G_N.
$$

Let $p_{N,t}^{(k)}$ be the $k$-point eigenvalue correlation function of $H_t$, and let $\rho_{k,1}$ be the universal microscopic GOE $k$-point correlation function. Fix an integer $k\ge1$, $L>0$, $\kappa\in(0,2)$, and a function $O\in W^{2,\infty}(\mathbb R^k)$ supported in $[-L,L]^k$. Here

$$
\lVert O\rVert_{W^{2,\infty}}=\sum_{\substack{\boldsymbol a\in\mathbb N^k\\ |\boldsymbol a|\le2}}\lVert\partial^{\boldsymbol a}O\rVert_\infty.
$$

There is $\tau_0=\tau_0(\kappa)>0$ such that, for every $0<\tau\le\tau_0$ and all sufficiently large $N$ (depending on $\tau$ and $\kappa$), with $t=N^{-\tau}$ one has, uniformly for $E\in[-2+\kappa,2-\kappa]$,

$$
\left|\int_{\mathbb R^k}O(\boldsymbol v)\left[\frac{p_{N,t}^{(k)}\!\left(E+\frac{v_1}{N\rho_{\mathrm{sc}}(E)},\ldots,E+\frac{v_k}{N\rho_{\mathrm{sc}}(E)}\right)}{\rho_{\mathrm{sc}}(E)^k}-\rho_{k,1}(\boldsymbol v)\right]d\boldsymbol v\right|
\le C_{L,\kappa}\lVert O\rVert_{W^{2,\infty}}\sqrt\tau.
$$

As with fixed-energy universality, correlation functions without densities are read as correlation measures tested against $O$.

## Depends on

- [Fixed-energy bulk universality](fixed-energy-bulk-universality.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](gaussian-divisible-matrix-and-ou-flow.md)

## Proof depends on

- [Homogenization of coupled Dyson Brownian motion](dyson-bm-homogenization-and-fixed-energy-relaxation.md)
- [Gaudin–Mehta sine-kernel limit of the GUE kernel at the origin](../../../point-processes/determinantal-spectral-processes/gaudin-mehta-sine-kernel-limit.md)
- [Optimal eigenvalue rigidity for generalized Wigner matrices](../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, *Comm. Pure Appl. Math.* 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Section 4, Lemma 4.1 and equation (4.5). Read in the [authors' manuscript](https://cims.nyu.edu/~bourgade/papers/WignerDysonMehta.pdf) (2015-09-14, the later version than arXiv v3), whose numbering these locators follow; the published numbering and text were not checked.
