# Fixed-energy bulk universality for generalized Wigner matrices

At every fixed energy $E \in (-2, 2)$ in the bulk of the semicircle law, uniformly on compact bulk intervals and without any energy averaging, the rescaled $k$-point eigenvalue correlation functions of a generalized Wigner matrix converge to the universal GOE ($\beta = 1$) or GUE ($\beta = 2$) limits.

Let $H$ be an $N \times N$ generalized Wigner matrix ($N \ge 2$) of symmetry class $\beta \in \{1, 2\}$ satisfying Bourgade–Erdős–Yau–Yin Definition 2.1 and moment condition (2.1) (doubly stochastic variance profile $c_1 N^{-1} \le s_{ij} \le C_1 N^{-1}$, uniform finite high moments $\mathbb{E}|\sqrt{N}\, h_{ij}|^p \le C_p$ up to a sufficiently large $p$, and in the complex Hermitian case $\beta = 2$, $\operatorname{Var}(\operatorname{Re} h_{ij}) \asymp \operatorname{Var}(\operatorname{Im} h_{ij})$ for $i \ne j$ with either $\operatorname{Re} h_{ij}, \operatorname{Im} h_{ij}$ independent or $h_{ij}$ isotropic). Fix $\kappa > 0$, an integer $k \ge 1$, and a continuous compactly supported test function $O : \mathbb{R}^k \to \mathbb{R}$. Let $p_N^{(k)}$ and $p_{N,\mathrm{G}}^{(k)}$ denote the $k$-point correlation functions of $H$ and of the matching GOE/GUE ensemble. Then, uniformly in $E \in [-2 + \kappa, 2 - \kappa]$,

$$
\lim_{N \to \infty} \int_{\mathbb{R}^k} O(\alpha_1, \dots, \alpha_k)\, \frac{1}{\rho_{\mathrm{sc}}(E)^k} \Bigl(p_N^{(k)} - p_{N,\mathrm{G}}^{(k)}\Bigr)\!\left(E + \frac{\alpha_1}{N \rho_{\mathrm{sc}}(E)}, \dots, E + \frac{\alpha_k}{N \rho_{\mathrm{sc}}(E)}\right) d\alpha_1 \cdots d\alpha_k = 0.
$$

## Depends on

- [Semicircle density](../semicircle-pdfreal.md)
- [Gaudin–Mehta sine-kernel limit of the GUE kernel at the origin](../../../../point-processes/determinantal-spectral-processes/gaudin-mehta-sine-kernel-limit.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Optimal eigenvalue rigidity for generalized Wigner matrices](../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](gaussian-divisible-matrix-and-ou-flow.md)
- [Green function comparison theorem for Wigner matrices](green-function-comparison-theorem.md)
- [Homogenization of coupled Dyson Brownian motion](dyson-bm-homogenization-and-fixed-energy-relaxation.md)
- [Gaudin–Mehta sine-kernel limit of the GUE kernel at the origin](../../../../point-processes/determinantal-spectral-processes/gaudin-mehta-sine-kernel-limit.md)

## Expansion

Decompose the fixed-energy universality proof into three stages following Bourgade–Erdős–Yau–Yin (2016), Sections 2–4:

1. **Gaussian-divisible fixed-energy universality:** apply homogenization of coupled Dyson Brownian motion together with quantitative control of the initial-data shift $\xi_s$ to establish fixed-energy correlation universality for $H_t$ (Lemma 4.1).
2. **Matching-moment reverse flow construction:** construct an initial generalized Wigner matrix $\tilde{H}_0$ whose OU evolution $\tilde{H}_t$ matches the first four moments of $H$ up to the comparison tolerance.
3. **Green function comparison at fixed energy:** transfer fixed-energy $k$-point correlation functions from $\tilde{H}_t$ to $H$ using the bulk Green function comparison lemma (Lemma 4.2) at scale $\eta = N^{-1-\varepsilon}$.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Section 2, Definition 2.1, equation (2.1), and Theorem 2.2.
