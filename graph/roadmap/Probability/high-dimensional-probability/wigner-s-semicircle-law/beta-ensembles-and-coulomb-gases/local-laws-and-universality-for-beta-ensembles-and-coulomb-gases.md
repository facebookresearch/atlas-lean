# Microscopic local laws for Coulomb gases and bulk universality of general beta-ensembles

General one-dimensional $\beta$-ensembles exhibit universal bulk local statistics agreeing with the Gaussian $\beta$-ensemble for every $\beta > 0$, while $d$-dimensional Coulomb gases ($d \ge 2$) satisfy optimal local electric-energy and charge-fluctuation laws down to the microscopic scale $N^{-1/d}$ at all temperatures.

1. **Bulk universality for 1D general $\beta$-ensembles:** Let $\mathbb{P}_{N,\beta,V}$ be a one-dimensional $\beta$-ensemble ($\beta > 0$) with a confining potential $V$ whose equilibrium density $\rho_V$ is supported on $[a, b]$ ($a < b$) in the one-cut regular regime. For every bulk energy $E \in (a, b)$ (so $\rho_V(E) > 0$), the local bulk statistics around $E$ agree asymptotically with the universal $\mathrm{sine}_\beta$ limit of the Gaussian $\beta$-ensemble in each of the following regimes:

    - for uniformly convex real-analytic potentials $V$ ($\inf_{\mathbb{R}} V'' > 0$), bulk gap universality and energy-averaged $k$-point correlation convergence over windows $b_N = N^{-1+\kappa}$ with $0 < \kappa \le 1/2$ (Bourgade–Erdős–Yau 2014, Theorem 2.1 and Corollary 2.2);
    - for non-convex real-analytic one-cut regular potentials $V$, energy-averaged $k$-point correlation convergence (Bourgade–Erdős–Yau 2012, Theorem 2.1);
    - for $C^{31}$ one-cut regular potentials $V$ via transport maps, universality of bulk gap statistics (Bekerman–Figalli–Guionnet 2015, Theorem 1.5); and
    - for $\beta \ge 1$ and $V \in C^4$ with $V''$ bounded below and growth $V(x) > (2 + \alpha)\log(1 + |x|)$, fixed-energy $k$-point correlation convergence at $E \in (a, b)$ without energy averaging (Landon–Sosoe–Yau 2019, Section 2).

2. **Microscopic local laws for $d$-dimensional Coulomb gases (Armstrong–Serfaty):** Let $\mathbb{P}_{N,\beta}$ be a $d$-dimensional ($d \ge 2$) Coulomb gas at any inverse temperature $\beta > 0$ with $C^{2,\alpha}$ potential $V$ whose equilibrium density $\mu_V$ is bounded above and below by positive constants on a compact subset $U \Subset \operatorname{int}(\Sigma)$. Then there exist constants $R_0(\beta) > 0$, $c > 0$, and $C(\beta) > 0$ such that for every cube $Q_R \subset N^{1/d} U$ of microscopic side length $R \ge R_0(\beta)$, the local electric energy $F_{Q_R}$ and local number discrepancy $D_{Q_R} := \sum_{i=1}^N \mathbf{1}_{N^{1/d} x_i \in Q_R} - \int_{Q_R} \mu_V(N^{-1/d} y)\, dy$ satisfy

    $$
    \mathbb{E}_{\mathbb{P}_{N,\beta}}\Bigl[\exp\bigl(c\, \beta\, F_{Q_R}\bigr)\Bigr] \le \exp\bigl(C(\beta) R^d\bigr), \qquad \mathbb{E}_{\mathbb{P}_{N,\beta}}\Bigl[\exp\bigl(c\, \beta\, R^{2 - d} D_{Q_R}^2\bigr)\Bigr] \le \exp\bigl(C(\beta) R^d\bigr),
    $$

    proving optimal-order local charge neutrality ($|D_{Q_R}| \lesssim R^{d - 1}$ in fluctuations) and electric-energy control down to the microscopic inter-particle scale $O(1)$ in blown-up coordinates (equivalently $O(N^{-1/d})$ in macroscopic coordinates).

## Depends on

- [One-cut regular equilibrium density and spectral curve](one-cut-regular-equilibrium-density-formula.md)
- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md)
- [Sandier–Serfaty electric energy splitting and jellium renormalized energy](electric-energy-splitting-and-renormalized-energy.md)

## Proof depends on

- [One-cut regular equilibrium density and spectral curve](one-cut-regular-equilibrium-density-formula.md)
- [Schwinger–Dyson (loop) equations for one-dimensional beta-ensembles](loop-equations-for-one-dimensional-beta-ensembles.md)
- [Johansson central limit theorem for linear statistics of beta-ensembles](johansson-clt-for-beta-ensemble-linear-statistics.md)
- [Leblé–Serfaty large deviation principle for Coulomb and Riesz gases](leble-serfaty-ldp-for-coulomb-gases.md)
- [Next-order partition-function expansion for logarithmic gases](next-order-free-energy/logarithmic-partition-function-expansion.md)
- [Next-order partition-function expansion for Riesz gases](next-order-free-energy/riesz-partition-function-expansion.md)

## Expansion

Decompose these two universality and local-law results into separate sub-theorems:

1. **1D $\beta$-ensemble optimal rigidity and local equilibrium:** prove rigidity $|\lambda_k - \gamma_{k,V}| \prec N^{-2/3} \hat{k}^{-1/3}$ for general $\beta > 0$ via loop equations, localize the Gibbs measure to $K$-particle intervals with frozen boundary conditions, and establish uniqueness of local Gibbs equilibrium via convex Dirichlet-form / Log-Sobolev comparison (Bourgade–Erdős–Yau 2012, 2014) or transport maps (Bekerman–Figalli–Guionnet 2015).
2. **2D and $d$-dimensional Coulomb multiscale bootstrap:** prove subadditivity of Neumann and Dirichlet local free energies on mesoscopic cubes, establish screening with quantitative boundary error, and bootstrap the exponential electric-energy and charge-discrepancy bounds from macroscopic scale $R = N^{1/d}$ down to the microscopic scale $R = R_0(\beta)$ (Armstrong–Serfaty 2021).

## Sources

- P. Bourgade, L. Erdős, and H.-T. Yau, *Universality of general $\beta$-ensembles*, Duke Math. J. 163 (2014), no. 6, 1127–1190, [DOI](https://doi.org/10.1215/00127094-2649752), Section 2, Theorem 2.1 and Corollary 2.2 (uniformly convex real-analytic potentials).
- P. Bourgade, L. Erdős, and H.-T. Yau, *Bulk universality of general $\beta$-ensembles with non-convex potential*, J. Math. Phys. 53 (2012), no. 9, 095221, [DOI](https://doi.org/10.1063/1.4751478), Theorem 2.1.
- F. Bekerman, A. Figalli, and A. Guionnet, *Transport maps for $\beta$-matrix models and universality*, Comm. Math. Phys. 338 (2015), no. 2, 589–619, [DOI](https://doi.org/10.1007/s00220-015-2384-y), Theorem 1.5 ($C^{31}$ one-cut regular potentials, bulk gap universality).
- B. Landon, P. Sosoe, and H.-T. Yau, *Fixed energy universality of Dyson Brownian motion*, Adv. Math. 346 (2019), 1137–1332, [DOI](https://doi.org/10.1016/j.aim.2019.02.010), Section 2 (fixed-energy universality for $\beta \ge 1$, $V \in C^4$ with $V''$ bounded below).
- S. Armstrong and S. Serfaty, *Local laws and rigidity for Coulomb gases at any temperature*, Ann. Probab. 49 (2021), no. 1, 46–121, [DOI](https://doi.org/10.1214/20-AOP1445), Section 1, Theorem 1 and Corollary 1.2.
