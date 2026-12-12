# Tightness of marked-domain interfaces under unforced crossing bounds

Let $\Omega$ be a bounded simply connected planar domain with distinct degenerate prime ends $a,b$. Take marked square-lattice polygonal domains $(\Omega_\delta^{\mathbb C};a_\delta,b_\delta)$ approximating $(\Omega;a,b)$ as in §1 of the source. For each $\delta$, let $\gamma^\delta$ be a simple random interface from $a_\delta$ to $b_\delta$, and let $\gamma_{\mathbb D}^\delta$ be its image under a conformal map of the polygonal domain to the disk with marked ends $-1,+1$.

Assume the uniform unforced crossing estimate of Condition G from §2: at time zero, there is a single $C>1$ for all the domains such that the probability of crossing an annulus in a component that does not separate $a_\delta,b_\delta$ is less than $1/2$ whenever $R/r>C$ and the inner circle meets the boundary. In the interface setting of the theorem the law of the remaining curve conditional on its past is the corresponding interface law in the slit domain, and the same bound is assumed throughout the domain family.

Then the laws of both $\gamma^\delta$ and $\gamma_{\mathbb D}^\delta$ are tight for the uniform curve metric modulo orientation-preserving reparametrizations, the Fréchet distance. Along any subsequence on which $\gamma_{\mathbb D}^\delta$ converges weakly, its limit is almost surely described by a chordal Loewner evolution with a driver that is locally Hölder continuous for every exponent $\alpha<1/2$. The discrete driving processes converge weakly to that driver in the locally uniform topology, and for some $\epsilon>0$ they satisfy

$$
\sup_{\delta>0}\mathbb E\!\left[\exp\!\left(\epsilon |W_t^\delta|/\sqrt t\right)\right]<\infty
\quad(t>0).
$$

Here the driver is for the image in the upper half-plane with endpoints $0,\infty$ and time normalized by $g_t(z)=z+2t/z+O(z^{-2})$.

## Depends on

- [Condition G2 for unforced annulus crossings](unforced-annulus-crossing-condition-g2.md)
- [Tight family of probability measures](../../convergence-of-measures/tightness-of-probability-measures/is-tight-family.md)
- [Solution of the Loewner equation on a set of times](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-loewner-solution-on.md)
- [Half-plane capacity](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/has-half-plane-capacity.md)
- [Hölder continuity on a set](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/holder-on.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Normalized Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)
- [Biholomorphic maps between open sets of the plane](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md)
- [Regular conditional distribution (kernel form)](../../foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Fréchet distance of curves](../../../ComputerScience/computational-geometry/curve-similarity/frechet-distance-of-curves.md)
- [Hypercubic lattice $\mathbb{Z}^d$](../../../GraphTheory/graph-families-and-operations/hypercubic-lattice-graphs/hypercubic-lattice.md)

## Proof depends on

- [Curve and Loewner driver convergence under Condition G2](curve-and-driver-convergence-under-g2.md)

## Expansion

Record the passage from disk laws to open curves in moving domains in Corollary 1.8 of Kemppainen–Smirnov, and the endpoint control at degenerate prime ends in Remark 1, as separate proof prerequisites.

## Sources

- D. Chelkak, H. Duminil-Copin, C. Hongler, A. Kemppainen and S. Smirnov, *Convergence of Ising interfaces to Schramm's SLE curves*, C. R. Math. Acad. Sci. Paris 352 (2014), 157–161, [doi:10.1016/j.crma.2013.12.002](https://doi.org/10.1016/j.crma.2013.12.002), §1, p. 158; §2, p. 159, Theorem 3, Condition G and Remarks 1–2.
- A. Kemppainen and S. Smirnov, *Random curves, scaling limits and Loewner evolutions*, Ann. Probab. 45 (2017), 698–779, [arXiv:1212.6215v3](https://arxiv.org/abs/1212.6215v3), pp. 9–10, Corollaries 1.7–1.8; §3.6, pp. 37–39.
