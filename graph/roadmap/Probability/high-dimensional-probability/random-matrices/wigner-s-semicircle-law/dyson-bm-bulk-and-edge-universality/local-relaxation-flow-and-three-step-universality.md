# Erdős–Yau–Yin three-step universality strategy and local relaxation flow

The three-step strategy establishes energy-averaged bulk universality for generalized Wigner matrices by combining optimal eigenvalue rigidity, fast local equilibration of Dyson Brownian motion on time scales $t \gg N^{-1}$, and Green function comparison to remove the small Gaussian perturbation.

Let $H$ be an $N \times N$ generalized Wigner matrix ($N \ge 2$) of symmetry class $\beta \in \{1, 2\}$ with doubly stochastic variance profile $c_1 N^{-1} \le s_{ij} \le C_1 N^{-1}$, uniform subexponential entry tails, and, for $\beta = 2$, real and imaginary parts of each $h_{ij}$ independent and identically distributed with law $\omega_{ij}$ (for $\beta = 1$, $\omega_{ij}$ is the law of $h_{ij}$), whose moments $m_k(i, j) := \int x^k\, d\omega_{ij}(x)$ satisfy $\inf_N \min_{i,j} \{ m_4(i, j)/m_2(i, j)^2 - m_3(i, j)^2/m_2(i, j)^3 \} > 1$ (Erdős–Yau–Yin, equation (2.19)). Let $p_N^{(k)}(x_1, \dots, x_k)$ denote the $k$-point eigenvalue correlation function of $H$ and $p_{N,\mathrm{G}}^{(k)}$ that of the corresponding GOE ($\beta = 1$) or GUE ($\beta = 2$) ensemble. Fix a bulk energy $E \in (-2, 2)$, an integer $k \ge 1$, and a compactly supported continuous test function $O \in C_c(\mathbb{R}^k)$. Then

$$
\lim_{b \to 0} \lim_{N \to \infty} \frac{1}{2 b} \int_{E - b}^{E + b} \int_{\mathbb{R}^k} O(\alpha_1, \dots, \alpha_k) \frac{1}{\rho_{\mathrm{sc}}(E)^k} \Bigl(p_N^{(k)} - p_{N,\mathrm{G}}^{(k)}\Bigr)\!\left(E' + \frac{\alpha_1}{N\rho_{\mathrm{sc}}(E)}, \dots, E' + \frac{\alpha_k}{N\rho_{\mathrm{sc}}(E)}\right) d\boldsymbol{\alpha}\, dE' = 0.
$$

For $\beta = 2$, the GUE limit equals the sine-kernel determinant $\det[K_{\mathrm{sine}}(\alpha_i, \alpha_j)]_{i,j=1}^k$ (Erdős–Schlein–Yau, Theorem 1.1; Erdős–Yau–Yin, Theorem 2.2).

## Depends on

- [Semicircle density](../semicircle-pdfreal.md)
- [Gaudin–Mehta sine-kernel limit of the GUE kernel at the origin](../../../../point-processes/determinantal-spectral-processes/gaudin-mehta-sine-kernel-limit.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Optimal eigenvalue rigidity for generalized Wigner matrices](../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](gaussian-divisible-matrix-and-ou-flow.md)
- [Green function comparison theorem for Wigner matrices](green-function-comparison-theorem.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-non-collision-and-matrix-brownian-motion.md)
- [Eigenvalues of matrix Brownian motion follow Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-brownian-motion-of-matrix-eigenvalues.md)
- [Gaudin–Mehta sine-kernel limit of the GUE kernel at the origin](../../../../point-processes/determinantal-spectral-processes/gaudin-mehta-sine-kernel-limit.md)

## Expansion

Break the three-step proof into its four core technical ingredients following Erdős–Yau (2017):

1. **Local relaxation measure:** construct the auxiliary Gibbs measure $\omega_t$ adding a quadratic confining potential $\frac{N}{2\tau}\sum_i (\lambda_i - \gamma_i)^2$ with $\tau \ll 1$ to the Gaussian $\beta$-ensemble, establishing a logarithmic Sobolev inequality with spectral gap $\asymp \tau^{-1}$ via Bakry–Émery curvature.
2. **Entropy and Dirichlet form dissipation:** bound the relative entropy $S(f_t \mid \omega_t)$ and Dirichlet form $D(f_t \mid \omega_t)$ along the local relaxation flow using optimal eigenvalue rigidity to prove fast convergence of local gap averages for $t \gg N^{-1}$.
3. **Comparison of original and local relaxation flows:** control the total variation / entropy distance between true Dyson Brownian motion $H_t$ and the local relaxation measure at time $t = N^{-1+\varepsilon_1}$.
4. **Moment-matching perturbation removal:** construct a generalized Wigner matrix $\tilde{H}_0$ whose OU evolution $\tilde{H}_t$ matches the first four moments of $H$ (with fourth-moment error $O(t)$) and apply the Green function comparison theorem to transfer bulk universality from $\tilde{H}_t$ to $H$.

## Sources

- L. Erdős, B. Schlein, and H.-T. Yau, *Universality of random matrices and local relaxation flow*, Invent. Math. 185 (2011), no. 1, 75–119, [DOI](https://doi.org/10.1007/s00222-010-0302-7), Theorem 1.1 and Theorem 2.1.
- L. Erdős, H.-T. Yau, and J. Yin, *Bulk universality for generalized Wigner matrices*, Probab. Theory Related Fields 154 (2012), no. 1–2, 341–407, [DOI](https://doi.org/10.1007/s00440-011-0390-3), Theorem 2.2 and equation (2.19).
- L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes in Mathematics 28, American Mathematical Society (2017), [AMS](https://doi.org/10.1090/cln/028).
