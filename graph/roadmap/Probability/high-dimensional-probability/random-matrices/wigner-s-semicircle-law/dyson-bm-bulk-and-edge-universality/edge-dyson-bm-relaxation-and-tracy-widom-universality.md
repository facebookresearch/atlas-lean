# Edge universality for beta-ensembles and generalized Wigner matrices

For one-cut regular $C^4$ $\beta$-ensembles ($\beta \ge 1$) and generalized Wigner matrices with subexponential tails, the joint distributions of rescaled extreme eigenvalues agree up to $O(N^{-\chi})$ with those of a reference ensemble (another such $\beta$-ensemble, respectively the GOE or GUE), and converge in distribution to the Tracy–Widom $\beta$ (stochastic Airy) edge laws.

1. **Edge universality for $\beta$-ensembles (Bourgade–Erdős–Yau, Theorem 2.1 and Corollary 2.2):** Let $\beta \ge 1$, and let $V, \widetilde{V} \in C^4(\mathbb{R})$ be regular confining potentials satisfying $\inf_{x \in \mathbb{R}} V''(x) \ge -2W$ (for some $W \ge 0$) and $V(x) > (2 + \alpha)\ln(1 + |x|)$ for some $\alpha > 0$ and large $|x|$ (and similarly for $\widetilde{V}$). Here $V$ is regular when its equilibrium density $\rho_V$ is positive on the interior of its support and vanishes like a square root at each endpoint (Bourgade–Erdős–Yau, equation (2.5)); $\mu_V$ is the $\beta$-ensemble with potential $V$ (Bourgade–Erdős–Yau, equation (2.2)), with particles ordered $\lambda_1 \le \dots \le \lambda_N$; and $\gamma_j$ is defined by $\int_{-\infty}^{\gamma_j} \rho_V(s)\, ds = j/N$ (Bourgade–Erdős–Yau, equation (2.6)). Assume the equilibrium densities $\rho_V$ and $\rho_{\widetilde{V}}$ are supported on single intervals $[A, B]$ and $[\widetilde{A}, \widetilde{B}]$ normalized so that $A = \widetilde{A} = 0$ with matching left-edge square-root profile $\rho_V(t) = \sqrt{t}(1 + O(t))$ and $\rho_{\widetilde{V}}(t) = \sqrt{t}(1 + O(t))$ as $t \to 0^+$. Then for any constant $\kappa < 2/5$ there exists $\chi > 0$ such that for every fixed $m \ge 1$ and every $O \in C_c^1(\mathbb{R}^m)$, there exists $C > 0$ such that for all $N$ and all index sets $\Lambda \subset \llbracket 1, N^\kappa \rrbracket$ with $|\Lambda| = m$,

    $$
    \left|\bigl(\mathbb{E}^{\mu_V} - \mathbb{E}^{\mu_{\widetilde{V}}}\bigr)\, O\!\left(\bigl(N^{2/3} j^{1/3} (\lambda_j - \gamma_j)\bigr)_{j \in \Lambda}\right)\right| \le C N^{-\chi}.
    $$

    In particular (Corollary 2.2), for fixed $m \in \mathbb{N}$, the rescaled smallest eigenvalues $(N/2)^{2/3}(\lambda_1 - A, \dots, \lambda_m - A)$ converge in distribution to $(\Lambda_1, \dots, \Lambda_m)$, the $m$ smallest eigenvalues of the stochastic Airy operator $-\partial_{xx} + x + \frac{2}{\sqrt{\beta}} b'_x$ on $\mathbb{R}_+$ (where $b'_x$ is white noise).

2. **Edge universality for generalized Wigner matrices (Bourgade–Erdős–Yau, Theorem 2.7):** Let $H$ be a generalized Wigner matrix satisfying Bourgade–Erdős–Yau Definition 2.6 with uniformly subexponentially decaying entries. For any $\kappa < 1/4$ there exists $\chi > 0$ such that for every fixed $m \ge 1$ and every smooth compactly supported $O : \mathbb{R}^m \to \mathbb{R}$, there exists $C > 0$ such that for all $N$ and all $\Lambda \subset \llbracket 1, N^\kappa \rrbracket$ with $|\Lambda| = m$,

    $$
    \left|\bigl(\mathbb{E}^{H} - \mathbb{E}^{\mu_{\mathrm{G}}}\bigr)\, O\!\left(\bigl(N^{2/3} j^{1/3} (\lambda_j - \gamma_j)\bigr)_{j \in \Lambda}\right)\right| \le C N^{-\chi},
    $$

    where $\mu_{\mathrm{G}}$ is the corresponding GOE ($\beta = 1$) or GUE ($\beta = 2$) ensemble, $\lambda_1 \le \dots \le \lambda_N$ are the ordered eigenvalues, and $\gamma_j$ is defined as in item 1 with the semicircle density $\rho_{\mathrm{sc}}$.

## Depends on

- [Dyson Brownian motion stochastic differential equation](../spectral-laws-and-dyson-bm/dyson-brownian-motion-sde.md)
- [General one-dimensional beta-ensemble with confining potential](../beta-ensembles-and-coulomb-gases/general-one-dimensional-beta-ensemble.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Tracy–Widom edge scaling limit for the Gaussian unitary ensemble](../../../../point-processes/determinantal-spectral-processes/gue-edge-scaling-tracy-widom-limit.md)

## Related regimes

The [Wigner edge limits overview](../../../../point-processes/determinantal-spectral-processes/wigner-edge-limits-by-ensemble.md) distinguishes this comparison from the sharp tail criterion for identically distributed real entries.

## Proof depends on

- [Dyson Brownian motion stochastic differential equation](../spectral-laws-and-dyson-bm/dyson-brownian-motion-sde.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-non-collision-and-matrix-brownian-motion.md)
- [Hydrodynamic limit of Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-hydrodynamic-limit-and-free-convolution.md)
- [Optimal eigenvalue rigidity for generalized Wigner matrices](../local-laws-and-rigidity/optimal-eigenvalue-rigidity-wigner.md)
- [Dyson Brownian motion coupling and discrete parabolic Hölder regularity](dyson-bm-coupling-and-parabolic-holder-regularity.md)
- [Green function comparison theorem for Wigner matrices](green-function-comparison-theorem.md)
- [Tracy–Widom edge scaling limit for the Gaussian unitary ensemble](../../../../point-processes/determinantal-spectral-processes/gue-edge-scaling-tracy-widom-limit.md)

## Expansion

Decompose the Bourgade–Erdős–Yau edge universality proof into three components following *Comm. Math. Phys.* 332 (2014):

1. **Global optimal edge rigidity for $\beta$-ensembles (Theorem 2.4):** establish $|\lambda_k - \gamma_k| \le N^{-2/3+\xi} \hat{k}^{-1/3}$ with stretched-exponential probability via loop equations and multiscale local laws.
2. **Local equilibrium edge measures and De Giorgi–Nash–Moser Hölder regularity:** localize the $\beta$-ensemble Gibbs measure near the spectral edge with frozen boundary particles and couple two Dyson Brownian motions on the localized system to obtain edge gap and extreme-eigenvalue matching.
3. **Transfer to generalized Wigner matrices (Theorem 2.7):** combine edge Green function comparison (two-moment matching) with the Gaussian $\beta$-ensemble edge law.

## Sources

- P. Bourgade, L. Erdős, and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), no. 1, 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), Section 2, Theorem 2.1, Corollary 2.2, Theorem 2.4, Definition 2.6, and Theorem 2.7.
- L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes in Mathematics 28, American Mathematical Society (2017), [AMS](https://doi.org/10.1090/cln/028).
