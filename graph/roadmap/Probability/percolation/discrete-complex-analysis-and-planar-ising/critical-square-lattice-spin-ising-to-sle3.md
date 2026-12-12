# Critical square-lattice spin-Ising interface convergence to $\mathrm{SLE}_3$

Let $\Omega$ be a bounded simply connected planar domain with distinct marked boundary points $a,b$ that are degenerate prime ends, meaning their impressions are singletons. Let $(\Omega_\delta;a_\delta,b_\delta)$ be approximations on the square grids $\delta\mathbb Z^2$ that are simply connected in the discrete sense, connected and with connected complement, with $a_\delta,b_\delta$ near $a,b$. Use polygonal domains associated to the grids, with the marked conformal maps to the disk sending the marks to $-1,+1$ and converging locally uniformly in $\Omega$ to a conformal map with the same marking.

Use the spin-Ising Gibbs law at zero external field and $\beta_c=\tfrac12\log(1+\sqrt2)$ for unit nearest-neighbor coupling. Fix boundary spins $-1$ on the counterclockwise arc from $a_\delta$ to $b_\delta$ and $+1$ on the complementary arc. Draw the interface from $a_\delta$ to $b_\delta$, with $+$ spins on its left and $-$ spins on its right, in the auxiliary square-octagon lattice. At a face with four alternating spins, take the rightmost or the leftmost continuation; the same limit holds for local resolutions such as tossing a coin at each ambiguity.

As $\delta\downarrow0$, the interface law converges weakly to chordal $\mathrm{SLE}_3$ from $a$ to $b$ in $\Omega$. The topology is that of the Fréchet distance, the infimum of the uniform distance between two oriented curves over their orientation-preserving reparametrizations, not just convergence of their Loewner drivers.

## Depends on

- [Gibbs probability of an Ising configuration](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-prob.md)
- [Ordinary chordal SLE trace](../../stochastic-calculus/capacity-two-chordal-loewner-trace-and-hausdorff/is-ordinary-chordal-sle.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Normalized Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)
- [Biholomorphic maps between open sets of the plane](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Solution of the Loewner equation on a set of times](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-loewner-solution-on.md)
- [Fréchet distance of curves](../../../ComputerScience/computational-geometry/curve-similarity/frechet-distance-of-curves.md)
- [Hypercubic lattice $\mathbb{Z}^d$](../../../GraphTheory/graph-families-and-operations/hypercubic-lattice-graphs/hypercubic-lattice.md)
- [Critical inverse temperature $\tfrac{1}{2}\log(1 + \sqrt{2})$ of the square lattice](../../../StatisticalMechanics/exact-solutions/onsager-s-solution-of-the-two-dimensional-ising/the-critical-point-of-the-square-lattice-ising-m/ons-beta-c.md)

## Proof depends on

- [Condition G2 for critical spin-Ising interfaces](critical-spin-ising-interface-condition-g2.md)
- [Condition G2 for critical square-lattice FK-Ising interfaces](critical-fk-ising-interface-condition-g2.md)
- [First marginal of the Edwards–Sokal coupling](../../../StatisticalMechanics/random-cluster-model/edwards-sokal-coupling-and-the-fk-representation/the-edwards-sokal-coupling/edwards-sokal-first-marginal.md)
- [Tightness of marked-domain interfaces under unforced crossing bounds](marked-domain-interface-tightness.md)
- [Identification of the spin-Ising Loewner driver](spin-ising-loewner-driver-identification.md)
- [Rohde–Schramm theorem on existence of the chordal SLE trace](../schramm-loewner-evolution/rohde-schramm-existence-of-sle-trace.md)

## Sources

- D. Chelkak, H. Duminil-Copin, C. Hongler, A. Kemppainen and S. Smirnov, *Convergence of Ising interfaces to Schramm's SLE curves*, C. R. Math. Acad. Sci. Paris 352 (2014), 157–161, [doi:10.1016/j.crma.2013.12.002](https://doi.org/10.1016/j.crma.2013.12.002), §1, p. 158, Eq. (1) and Theorem 1 (model, turns and curve topology); §2, pp. 159–160, Theorem 3 and Remarks 1 and 4 (tightness, degenerate prime ends and spin crossing comparison); §3, pp. 160–161 (marked approximation and driver identification).
- D. Chelkak and S. Smirnov, *Universality in the 2D Ising model and conformal invariance of fermionic observables*, Invent. Math. 189 (2012), 515–580, [arXiv:0910.2045v2](https://arxiv.org/abs/0910.2045v2), pp. 8–9 and §2.2, pp. 15–17 (leftmost paths and coin-toss resolution).
