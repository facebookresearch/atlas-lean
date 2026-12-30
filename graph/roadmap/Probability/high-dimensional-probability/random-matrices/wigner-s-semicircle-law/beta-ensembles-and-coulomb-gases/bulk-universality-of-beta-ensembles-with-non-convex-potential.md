# Bulk universality of beta-ensembles with non-convex analytic potential

Let $\mathbb{P}_{N,\beta,V}$ be a [one-dimensional $\beta$-ensemble](general-one-dimensional-beta-ensemble.md) with $\beta > 0$ and a non-convex real-analytic confining potential $V$. Assume the one-cut regular regime, with the equilibrium density $\rho_V$ supported on $[a, b]$, $a < b$. Then for every bulk energy $E \in (a, b)$ (so $\rho_V(E) > 0$), the $k$-point correlation functions, averaged over energies around $E$, agree asymptotically with those of the universal
$\mathrm{sine}_\beta$ limit of the Gaussian $\beta$-ensemble (Bourgade–Erdős–Yau 2012, Theorem 2.1).

## Expansion

A good expansion starts by checking the statement against the source at the locator below, with its hypotheses on $V$, whether it covers convex potentials as well, and the size of the energy windows. This node is still to be broken down;
the expansion then follows the source's proof, checks each step against it, in particular what replaces the convexity of $V$, and states and links:

- optimal rigidity $|\lambda_k - \gamma_{k,V}| \prec N^{-2/3}\hat k^{-1/3}$, where $\gamma_{k,V}$ are the quantiles of $\rho_V$ and $\hat k = \min(k, N + 1 - k)$, from the loop equations;
- the localization of the Gibbs measure to intervals of $K$ particles with frozen boundary conditions;
- the comparison of the local equilibria, by a convexity argument for Dirichlet forms or a logarithmic Sobolev inequality;
- a page for the $\mathrm{sine}_\beta$ limit of the bulk of the Gaussian $\beta$-ensemble, which has no page yet; the page on the [sine-kernel limit](../../../../point-processes/determinantal-spectral-processes/gaudin-mehta-sine-kernel-limit.md)
  covers the unitary case $\beta = 2$.

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [One-cut regular equilibrium density and spectral curve](one-cut-regular-equilibrium-density-formula.md)

## Proof depends on

- [One-cut regular equilibrium density and spectral curve](one-cut-regular-equilibrium-density-formula.md)
- [Schwinger–Dyson (loop) equations for one-dimensional beta-ensembles](loop-equations-for-one-dimensional-beta-ensembles.md)

## Sources

- P. Bourgade, L. Erdős, and H.-T. Yau, *Bulk universality of general $\beta$-ensembles with non-convex potential*, J. Math. Phys. 53 (2012), no. 9, 095221, [DOI](https://doi.org/10.1063/1.4751478), Theorem 2.1 (not read; unverified).
