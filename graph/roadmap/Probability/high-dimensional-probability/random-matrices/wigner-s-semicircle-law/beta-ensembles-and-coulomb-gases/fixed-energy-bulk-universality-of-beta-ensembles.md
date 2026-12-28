# Fixed-energy bulk universality of beta-ensembles

Let $\mathbb{P}_{N,\beta,V}$ be a [one-dimensional $\beta$-ensemble](general-one-dimensional-beta-ensemble.md) with $\beta \ge 1$ and a confining potential $V \in C^4$ such that $V''$ is bounded below and $V(x) > (2 + \alpha)\log(1 + |x|)$ for some $\alpha > 0$. Assume the one-cut regular regime, with the equilibrium density $\rho_V$ supported on $[a, b]$, $a < b$. Then for every bulk energy $E \in (a, b)$ (so $\rho_V(E) > 0$), the $k$-point correlation functions at the fixed energy $E$, without
averaging over energies, agree asymptotically with those of the universal $\mathrm{sine}_\beta$ limit of the Gaussian $\beta$-ensemble (Landon–Sosoe–Yau 2019, Section 2).

## Expansion

A good expansion starts by finding the theorem in the section of the source given below, with its number, and by checking the statement against it: the class of $V$, and the growth condition with the
range of $\alpha$ and of $x$. This node is still to be broken down; the expansion then follows the source's proof through Dyson Brownian motion, checks each step against it, and states and links:

- the Dyson Brownian motion that leaves the $\beta$-ensemble of $V$ invariant;
- fixed-energy universality for Dyson Brownian motion after a short time, which is the subject of the source, and the condition on the initial positions that it needs;
- that condition for the $\beta$-ensemble of $V$;
- a page for the $\mathrm{sine}_\beta$ limit of the bulk of the Gaussian $\beta$-ensemble, which has no page yet; the page on the [sine-kernel limit](../../../../point-processes/determinantal-spectral-processes/gaudin-mehta-sine-kernel-limit.md)
  covers the unitary case $\beta = 2$.

For generalized Wigner matrices, the pages on [coupling](../dyson-bm-bulk-and-edge-universality/dyson-bm-coupling-and-parabolic-holder-regularity.md) and
[homogenization](../dyson-bm-bulk-and-edge-universality/dyson-bm-homogenization-and-fixed-energy-relaxation.md) of Dyson Brownian motion state results of this kind from another work.

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [One-cut regular equilibrium density and spectral curve](one-cut-regular-equilibrium-density-formula.md)

## Proof depends on

- [One-cut regular equilibrium density and spectral curve](one-cut-regular-equilibrium-density-formula.md)
- [Dyson Brownian motion stochastic differential equation](../spectral-laws-and-dyson-bm/dyson-brownian-motion-sde.md)

## Sources

- B. Landon, P. Sosoe, and H.-T. Yau, *Fixed energy universality of Dyson Brownian motion*, Adv. Math. 346 (2019), 1137–1332, [DOI](https://doi.org/10.1016/j.aim.2019.02.010), Section 2 (fixed-energy universality for $\beta \ge 1$, $V \in C^4$ with $V''$ bounded below) (not read; unverified).
