# Critical square-lattice FK-Ising interface convergence to $\mathrm{SLE}_{16/3}$

Let $\Omega$ be a bounded simply connected planar domain with distinct marked boundary points $a,b$ that are degenerate prime ends, meaning their impressions are singletons. Let $(\Omega_\delta;a_\delta,b_\delta)$ be approximations on the square grids $\delta\mathbb Z^2$ that are simply connected in the discrete sense, connected and with connected complement, with $a_\delta,b_\delta$ near $a,b$. Use polygonal domains associated to the grids, with the marked conformal maps to the disk sending the marks to $-1,+1$ and converging locally uniformly in $\Omega$ to a conformal map with the same marking.

Use the Fortuin–Kasteleyn random-cluster law at $q=2$ and $p_c=p_{sd}(2)=\sqrt2/(1+\sqrt2)$. The primal boundary-wiring graph connects the vertices along the counterclockwise arc from $b_\delta$ to $a_\delta$ and leaves the complementary arc free. The dual law has the opposite wiring. Draw the unique exploration path from $a_\delta$ to $b_\delta$ separating the primal cluster joined to its wired arc from the dual cluster joined to the other arc, with the square-octagon resolution of medial self-touchings.

As $\delta\downarrow0$, the exploration law converges weakly to chordal $\mathrm{SLE}_{16/3}$ from $a$ to $b$ in $\Omega$. The topology is that of the Fréchet distance, the infimum of the uniform distance between two oriented curves over their orientation-preserving reparametrizations. The simplicity of the modified discrete path does not impose simplicity on the limiting trace.

## Depends on

- [Random-cluster probability with a boundary wiring](../../../StatisticalMechanics/random-cluster-model/fkg-inequality-and-monotonicity-of-random-cluste/bc-prob.md)
- [Ordinary chordal SLE trace](../../stochastic-calculus/capacity-two-chordal-loewner-trace-and-hausdorff/is-ordinary-chordal-sle.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Normalized Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)
- [Biholomorphic maps between open sets of the plane](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Fréchet distance of curves](../../../ComputerScience/computational-geometry/curve-similarity/frechet-distance-of-curves.md)
- [Hypercubic lattice $\mathbb{Z}^d$](../../../GraphTheory/graph-families-and-operations/hypercubic-lattice-graphs/hypercubic-lattice.md)
- [Dual square lattice](../../../GraphTheory/planar-graphs-and-minors/self-duality-of-the-square-lattice/dual-lattice.md)
- [Self-dual point $p_{sd}(q) = \sqrt q/(1 + \sqrt q)$](../../../StatisticalMechanics/random-cluster-model/critical-point-of-the-random-cluster-model/the-self-dual-point-of-the-planar-random-cluster/self-dual-point.md)

## Proof depends on

- [Condition G2 for critical square-lattice FK-Ising interfaces](critical-fk-ising-interface-condition-g2.md)
- [Tightness of marked-domain interfaces under unforced crossing bounds](marked-domain-interface-tightness.md)
- [Identification of the FK-Ising Loewner driver](fk-ising-loewner-driver-identification.md)
- [Rohde–Schramm theorem on existence of the chordal SLE trace](../schramm-loewner-evolution/rohde-schramm-existence-of-sle-trace.md)

## Sources

- D. Chelkak, H. Duminil-Copin, C. Hongler, A. Kemppainen and S. Smirnov, *Convergence of Ising interfaces to Schramm's SLE curves*, C. R. Math. Acad. Sci. Paris 352 (2014), 157–161, [doi:10.1016/j.crma.2013.12.002](https://doi.org/10.1016/j.crma.2013.12.002), §1, p. 158, Eq. (1) and Theorem 2; §2, pp. 159–160, Theorems 3–4 and Remark 1 (tightness and endpoint assumption); §3, p. 160 (marked approximation and reference to the FK driver proof).
- A. Kemppainen and S. Smirnov, *Random curves, scaling limits and Loewner evolutions*, Ann. Probab. 45 (2017), 698–779, [arXiv:1212.6215v3](https://arxiv.org/abs/1212.6215v3), Corollaries 1.7–1.8 and Theorem 1.9, pp. 9–11 (topologies and domain convergence).
- H. Duminil-Copin and S. Smirnov, *Conformal invariance of lattice models*, Clay Math. Proc. 15 (2012), 213–276, [authors' copy](https://www.ihes.fr/~duminil/publi/2011smirnovduminil.pdf), §6.3, pp. 256–257, Proposition 6.7 (limiting driver).
