# Identification of the spin-Ising Loewner driver

Let $(\Omega;a,b)$ be a bounded simply connected planar domain with distinct marked boundary points that are degenerate prime ends. Let $(\Omega_\delta;a_\delta,b_\delta)$ be simply connected polygonal approximations on the square grid of mesh $\delta$, with the marked conformal maps converging locally uniformly as in §3 of the source. Use the critical spin-Ising interfaces with Dobrushin boundary conditions ($-$ on the counterclockwise arc from $a_\delta$ to $b_\delta$, $+$ on the other). Draw the interfaces on the square-octagon lattice with the leftmost or rightmost resolution of alternating spins.

Map the discrete domains to the upper half-plane with the ends at $0,\infty$. Use the Loewner time $t$ for which the hydrodynamically normalized map has expansion $g_t(z)=z+2t/z+O(z^{-2})$. For any subsequential limit of these interface laws and the corresponding drivers in the curve and locally uniform driver topologies of Theorem 3, the limiting driver has the law of $(\sqrt{3}\,B_t)_{t\ge0}$, where $B$ is standard real Brownian motion started at $0$.

## Depends on

- [Condition G2 for critical spin-Ising interfaces](critical-spin-ising-interface-condition-g2.md)
- [Curve and Loewner driver convergence under Condition G2](curve-and-driver-convergence-under-g2.md)
- [Solution of the Loewner equation on a set of times](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-loewner-solution-on.md)
- [Half-plane capacity](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/has-half-plane-capacity.md)
- [Standard real Brownian motion](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-standard-brownian-motion.md)
- [Gibbs probability of an Ising configuration](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-prob.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Normalized Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)
- [Biholomorphic maps between open sets of the plane](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Spin-Ising fermionic martingale in the slit domain](spin-ising-slit-fermionic-martingale.md)
- [Conformal invariance of the critical 2D Ising fermionic observables](conformal-invariance-of-ising-fermionic-observable.md)
- [Curve and Loewner driver convergence under Condition G2](curve-and-driver-convergence-under-g2.md)
- [Lévy's characterisation of Brownian motion](../../stochastic-calculus/it-s-formula/is-brownian-real-of-martingale-sq-sub.md)

## Expansion

Separate the convergence of the normalized fermion in the random slit domains, the locally bounded martingale limit, and the stopped coefficient comparison at infinity, as located in §3 and Eq. (3).

## Sources

- D. Chelkak, H. Duminil-Copin, C. Hongler, A. Kemppainen and S. Smirnov, *Convergence of Ising interfaces to Schramm's SLE curves*, C. R. Math. Acad. Sci. Paris 352 (2014), 157–161, [doi:10.1016/j.crma.2013.12.002](https://doi.org/10.1016/j.crma.2013.12.002), §1, pp. 158–159 (setting and Eq. (2)); §3, pp. 160–161, proof of Theorem 1 and Eq. (3) (limiting driver).
