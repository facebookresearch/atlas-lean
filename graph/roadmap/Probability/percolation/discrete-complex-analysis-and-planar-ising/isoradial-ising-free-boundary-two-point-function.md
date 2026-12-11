# Critical Ising two-point function with free boundary conditions on isoradial graphs

In a smooth simply connected domain the rescaled critical Ising two-point function with free boundary conditions has a universal limit on bounded-angle isoradial lattices.

Let $\Omega\subset\mathbb C$ be a bounded simply connected domain with $C^1$ boundary and let $\Omega_\delta$ be approximations by $\delta$-isoradial lattices with a common bounded-angles parameter. Assume that each boundary is within Euclidean distance $C\delta$ of the other, for a fixed $C$ and all small $\delta$. Use face spins with $e^{-2\beta J_e}=\tan(\theta_e/2)$, where $\theta_e$ is the rhombus half-angle at the primal endpoints of $e$. Do not constrain the spins on the boundary. For face centers $u_\delta,w_\delta$ tending to distinct interior points $u,w$, one has

$$
\delta^{-1/4}\,\mathbb E^{\mathrm f}_{\Omega_\delta}[\sigma_{u_\delta}\sigma_{w_\delta}]
\longrightarrow C_\sigma^2 S_\Omega^{\mathrm f}(u,w),
$$

where $C_\sigma$ is the [universal amplitude per spin](universal-full-plane-ising-two-point-amplitude.md). In the upper half-plane $\mathbb H=\{z\in\mathbb C:\operatorname{Im}z>0\}$, the two-point function is

$$
S_{\mathbb H}^{\mathrm f}(a,b)=M(a)M(b)\left(\frac{q^{-1/2}-q^{1/2}}{2}\right)^{1/2},
\qquad M(a)=2^{1/4}(2\operatorname{Im}a)^{-1/8},\quad q=\left|\frac{a-b}{a-\overline b}\right|,
$$

For any conformal bijection $\varphi:\Omega\to\mathbb H$ (a holomorphic bijection), covariance of weight $1/8$ at each argument defines $S_\Omega^\mathrm f$ by

$$
S_\Omega^{\mathrm f}(u,w)=|\varphi'(u)\varphi'(w)|^{1/8}S_{\mathbb H}^{\mathrm f}(\varphi(u),\varphi(w)).
$$

## Expansion

State the exact order–disorder duality for free and wired boundaries and the limit of the free-to-wired two-point ratio; distinguish this from partition-function duality without insertions.

## Depends on

- [Isoradial graph and rhombic lattice](isoradial-graph-and-rhombic-lattice.md)
- [Gibbs probability of an Ising configuration](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-prob.md)
- [Expectation under a finite weight](../../moments/finite-probability-moments-least-squares-and-mod/expectation.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Interior of a subset](../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Universal full-plane critical Ising two-point amplitude on isoradial graphs](universal-full-plane-ising-two-point-amplitude.md)
- [Normalized Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): for $\varphi'$, specialize to a complex-linear derivative on $\mathbb C$.
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Convergence of the normalized two-point Ising spinor on isoradial graphs](normalized-two-point-ising-spinor-on-isoradial-graphs.md)
- [Ratios of wired Ising two-point functions on isoradial graphs](isoradial-ising-two-point-correlation-ratios.md)
- [Universal full-plane critical Ising two-point amplitude on isoradial graphs](universal-full-plane-ising-two-point-amplitude.md)

## Sources

- D. Chelkak, K. Izyurov, and R. Mahfouf, *Universality of spin correlations in the Ising model on isoradial graphs*, Ann. Probab. 51 (2023), 840–898, [arXiv:2104.12858v1](https://arxiv.org/abs/2104.12858v1), §2.1, Eq. (2.5), Corollary 4.9, Eqs. (4.21)–(4.23), and Corollary 4.14, pp. 10–11, 34–35 and 38 of the authors' version.
- D. Chelkak, C. Hongler, and K. Izyurov, *Conformal invariance of spin correlations in the planar Ising model*, Ann. of Math. (2) 181 (2015), 1087–1138, [journal PDF](https://annals.math.princeton.edu/wp-content/uploads/annals-v181-n3-p05-p.pdf), Eqs. (1.2)–(1.3) and Theorem 1.1, p. 1091, for the half-plane formula and the square-lattice result.
