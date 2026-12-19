# Critical Ising spin correlations with plus boundary conditions on isoradial graphs

With plus boundary conditions, every rescaled critical spin correlation on bounded-angle isoradial approximations has the square-lattice continuum limit, with one common spin-normalization constant per insertion.

Let $\Omega\subset\mathbb C$ be a bounded simply connected domain. As $\delta\downarrow0$, take simply connected discrete domains $\Omega_\delta$ on $\delta$-isoradial graphs whose boundaries converge to $\partial\Omega$ in Hausdorff distance: for each $\varepsilon>0$, both boundaries lie in the other's Euclidean $\varepsilon$-neighborhood for all sufficiently small $\delta$. The graphs have the same angle bound $\theta_e\in[\eta,\pi/2-\eta]$ for some $\eta>0$. The face spins have critical couplings $e^{-2\beta J_e}=\tan(\theta_e/2)$, using the half-angle at the primal endpoints of $e$. Fix the exterior spin to $+1$. For $n\ge1$ and interior face centers $a_1^\delta,\ldots,a_n^\delta$ converging to distinct points $a_1,\ldots,a_n\in\Omega$, one has

$$
\delta^{-n/8}\,\mathbb E^+_{\Omega_\delta}\!\left[\prod_{k=1}^n\sigma_{a_k^\delta}\right]
\longrightarrow C_\sigma^n\,S_\Omega^+(a_1,\ldots,a_n).
$$

Here $C_\sigma$ is the [universal full-plane amplitude per spin](universal-full-plane-ising-two-point-amplitude.md), not a function of the local embedding. The continuum function is the one for the square lattice in the same continuum normalization. In the upper half-plane $\mathbb H$ it is

$$
S_{\mathbb H}^+(a_1,\ldots,a_n)
=\prod_{k=1}^n(2\operatorname{Im}a_k)^{-1/8}
\left(2^{-n/2}\sum_{\mu\in\{-1,1\}^n}
\prod_{1\le k<m\le n}\left|\frac{a_k-a_m}{a_k-\overline{a_m}}\right|^{\mu_k\mu_m/2}\right)^{1/2}.
$$

where $\mathbb H=\{z\in\mathbb C:\operatorname{Im}z>0\}$, and the empty pair product for $n=1$ is $1$.

For a conformal bijection $\varphi:\Omega\to\Omega'$ (a holomorphic bijection), it satisfies

$$
S_\Omega^+(a_1,\ldots,a_n)
=S_{\Omega'}^+(\varphi(a_1),\ldots,\varphi(a_n))
\prod_{k=1}^n|\varphi'(a_k)|^{1/8}.
$$

Along every sequence with mesh tending to zero and boundary Hausdorff convergence as above, the convergence is uniform in configurations whose marked points stay a fixed positive distance from the boundary and from one another. The isoradial grids may vary arbitrarily along the sequence provided the angle bound is common to them.

## Expansion

State the multi-point branched-spinor convergence and its local logarithmic derivative estimate, and the integrated ratios and normalization by pair fusion or boundary asymptotics. The two-point spinor and ratio theorems are the corresponding two-point steps, not replacements for the multi-point results. Separate the boundary comparison estimates from the local limits.

## Depends on

- [Isoradial graph and rhombic lattice](isoradial-graph-and-rhombic-lattice.md)
- [Gibbs probability of an Ising configuration](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-prob.md)
- [Expectation under a finite weight](../../moments/finite-probability-moments-least-squares-and-mod/expectation.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Interior of a subset](../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Universal full-plane critical Ising two-point amplitude on isoradial graphs](universal-full-plane-ising-two-point-amplitude.md)
- [Normalized Riemann mapping theorem](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): for $\varphi'$, specialize to a complex-linear derivative on $\mathbb C$.
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

- [Universal full-plane critical Ising two-point amplitude on isoradial graphs](universal-full-plane-ising-two-point-amplitude.md)

## Informally uses

- [Convergence of the normalized two-point Ising spinor on isoradial graphs](normalized-two-point-ising-spinor-on-isoradial-graphs.md)
- [Ratios of wired Ising two-point functions on isoradial graphs](isoradial-ising-two-point-correlation-ratios.md)

## Sources

- D. Chelkak, K. Izyurov, and R. Mahfouf, *Universality of spin correlations in the Ising model on isoradial graphs*, Ann. Probab. 51 (2023), 840–898, [arXiv:2104.12858v1](https://arxiv.org/abs/2104.12858v1), §1.2, p. 4, for the common angle bound and unrelated grids at different meshes; Eq. (1.6) and Theorem 1.3 at $m=0$, pp. 4–5; §2.1 for the plus and wired conventions, p. 10; Remark 4.15(ii), p. 39 of the authors' version.
- D. Chelkak, C. Hongler, and K. Izyurov, *Conformal invariance of spin correlations in the planar Ising model*, Ann. of Math. (2) 181 (2015), 1087–1138, [journal PDF](https://annals.math.princeton.edu/wp-content/uploads/annals-v181-n3-p05-p.pdf), Eqs. (1.4)–(1.5) and Theorem 1.2, p. 1092, for the continuum function, covariance, and square-lattice result; §2.6, p. 1107, for boundary Hausdorff approximation; §2.9, pp. 1114–1116, for the multi-point normalization step.
