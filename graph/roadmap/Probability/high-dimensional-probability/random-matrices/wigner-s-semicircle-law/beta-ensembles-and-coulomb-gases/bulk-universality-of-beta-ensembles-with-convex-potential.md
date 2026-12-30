# Bulk universality of beta-ensembles with uniformly convex analytic potential

Let $\mathbb{P}_{N,\beta,V}$ be a [one-dimensional $\beta$-ensemble](general-one-dimensional-beta-ensemble.md) with $\beta > 0$ and a real-analytic confining potential $V$ that is uniformly convex, that is, $\inf_{\mathbb{R}} V'' > 0$. Assume the one-cut regular regime, with the equilibrium density $\rho_V$ supported on $[a, b]$, $a < b$. Then for every bulk energy $E \in (a, b)$ (so $\rho_V(E) > 0$), the local bulk statistics around $E$ agree asymptotically with the universal
$\mathrm{sine}_\beta$ limit of the Gaussian $\beta$-ensemble, both for the bulk gaps and for the $k$-point correlation functions averaged over energy windows of size $b_N = N^{-1+\kappa}$ with $0 < \kappa \le 1/2$
(Bourgade–Erdős–Yau 2014, Theorem 2.1 and Corollary 2.2).

## Expansion

A good expansion starts by checking the statement against the source at the locators below, with its hypotheses on $V$ and the meaning of the two kinds of convergence. This node is still to be broken down;
the expansion then follows the source's proof, checks each step against it, and states and links:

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

- P. Bourgade, L. Erdős, and H.-T. Yau, *Universality of general $\beta$-ensembles*, Duke Math. J. 163 (2014), no. 6, 1127–1190, [DOI](https://doi.org/10.1215/00127094-2649752), Section 2, Theorem 2.1 and Corollary 2.2 (uniformly convex real-analytic potentials) (not read; unverified).
