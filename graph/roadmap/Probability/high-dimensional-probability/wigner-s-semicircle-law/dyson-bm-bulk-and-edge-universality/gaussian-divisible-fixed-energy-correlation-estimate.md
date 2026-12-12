# Gaussian-divisible fixed-energy correlation estimate

Fix $\beta\in\{1,2\}$. Let $H_0=(h_{ij})$ be an $N\times N$ real symmetric ($\beta=1$) or complex Hermitian ($\beta=2$) generalized Wigner matrix: its upper-triangular entries are independent and centered, their variances satisfy

$$
\sum_{i=1}^N\mathbb{E}|h_{ij}|^2=1,
\qquad
cN^{-1}\le\mathbb{E}|h_{ij}|^2\le CN^{-1},
$$

and, in the complex case, the real and imaginary parts of each off-diagonal entry have comparable variances and are either independent or jointly isotropic. Assume also that, for one fixed $p\ge10$,

$$
\sup_{N,i,j}\mathbb{E}|\sqrt N\,h_{ij}|^p<\infty.
$$

This fixed-$p$ condition is weaker than the all-moments hypothesis on the general generalized-Wigner page. Let $G_N$ be an independent GOE ($\beta=1$) or GUE ($\beta=2$) matrix. For $t\ge0$, set

$$
H_t=e^{-t/2}H_0+\sqrt{1-e^{-t}}\,G_N.
$$

Let $p_{N,t}^{(k)}$ be the $k$-point eigenvalue correlation function of $H_t$, and let $\rho_{k,\beta}$ be the universal microscopic GOE/GUE $k$-point correlation function in symmetry class $\beta$. Fix an integer $k\ge1$, $L>0$, $\kappa\in(0,2)$, and a function $O\in W^{2,\infty}(\mathbb R^k)$ supported in $[-L,L]^k$. Here

$$
\lVert O\rVert_{W^{2,\infty}}=\sum_{\substack{\boldsymbol a\in\mathbb N^k\\ |\boldsymbol a|\le2}}\lVert\partial^{\boldsymbol a}O\rVert_\infty.
$$

There is $\tau_0=\tau_0(\kappa)>0$ such that, for every $0<\tau\le\tau_0$ and all sufficiently large $N$ (depending on $\tau$ and $\kappa$), with $t=N^{-\tau}$ one has, uniformly for $E\in[-2+\kappa,2-\kappa]$,

$$
\left|\int_{\mathbb R^k}O(\boldsymbol v)\left[\frac{p_{N,t}^{(k)}\!\left(E+\frac{v_1}{N\rho_{\mathrm{sc}}(E)},\ldots,E+\frac{v_k}{N\rho_{\mathrm{sc}}(E)}\right)}{\rho_{\mathrm{sc}}(E)^k}-\rho_{k,\beta}(\boldsymbol v)\right]d\boldsymbol v\right|
\le C_{L,\kappa}\lVert O\rVert_{W^{2,\infty}}\sqrt\tau.
$$

As with fixed-energy universality, correlation functions without densities are read as correlation measures tested against $O$.

## Depends on

- [Fixed-energy bulk universality](fixed-energy-bulk-universality.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](gaussian-divisible-matrix-and-ou-flow.md)

## Proof depends on

- [Homogenization of coupled Dyson Brownian motion](dyson-bm-homogenization-and-fixed-energy-relaxation.md)
- [Optimal eigenvalue rigidity for generalized Wigner matrices](../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)

## Expansion

The proof of Lemma 4.1 still needs pages for the GOE correlation asymptotics of Lemma 4.3 (credited there to [30, Theorem 3] and [5]), the Fourier-support reduction and Gaussian calculation in Lemmas 4.4–4.10, and the mesoscopic linear-statistics central limit estimates of Theorem 5.4 and Lemma 5.6. These are the missing steps between Dyson-Brownian-motion homogenization and the displayed fixed-energy estimate.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, *Comm. Pure Appl. Math.* 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Section 1, manuscript p. 3 ("Our proof also applies to the third symmetry class" and the real symmetric case is treated as the technically most complicated one), Section 2.1 (including its statement that the Hermitian setting is similar), Theorem 2.2 ("symmetric or Hermitian"), Section 4, Lemma 4.1 and equation (4.5). Read in the [authors' manuscript](https://cims.nyu.edu/~bourgade/papers/WignerDysonMehta.pdf) (2015-09-14, the later version than arXiv v3), whose numbering these locators follow; the published numbering and text were not checked.
