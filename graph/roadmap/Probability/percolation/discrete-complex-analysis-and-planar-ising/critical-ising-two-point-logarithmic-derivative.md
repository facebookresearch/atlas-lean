# Local logarithmic derivative of the critical Ising two-point function

Moving one spin by a nearest-neighbor step changes the logarithm of the wired two-point function to first order by the subleading coefficient of the limiting branched spinor.

Use the critical isoradial approximations, wired boundary conditions and bounded simply connected domain $\Omega$ with $C^1$ boundary of the [normalized two-point spinor theorem](normalized-two-point-ising-spinor-on-isoradial-graphs.md). Let $u_0,u_1$ be neighboring face centers adjacent to the primal vertex $v$ on the lattice of mesh $\delta$. Let $w$ be a second face center, with $v,w$ at definite positive distance from each other and from the boundary. Use their positions as complex coordinates. For the continuum spinor $f_{\Omega;v,w}$, define $A_\Omega(v,w)$ by the expansion on the sheet normalized at $v$:

$$
f_{\Omega;v,w}(z)=e^{-i\pi/4}(z-v)^{-1/2}\left(1+2A_\Omega(v,w)(z-v)+O(|z-v|^2)\right).
$$

Then

$$
\log\frac{\mathbb E_{\Omega_\delta}^{\mathrm w}[\sigma_{u_1}\sigma_w]}{\mathbb E_{\Omega_\delta}^{\mathrm w}[\sigma_{u_0}\sigma_w]}
=\operatorname{Re}\bigl((u_1-u_0)A_\Omega(v,w)\bigr)+o(\delta),
$$

with uniform error for such separated interior positions and the common bounded-angle condition: the supremum of the absolute error divided by $\delta$ tends to zero.

## Expansion

State the discrete contour identity for the difference of the two corner values and the difference asymptotics of the two full-plane inverse-square-root kernels. These estimates must be uniform as the lattice changes.

## Depends on

- [Convergence of the normalized two-point Ising spinor on isoradial graphs](normalized-two-point-ising-spinor-on-isoradial-graphs.md)
- [Isoradial graph and rhombic lattice](isoradial-graph-and-rhombic-lattice.md)
- [Gibbs probability of an Ising configuration](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-prob.md)
- [Expectation under a finite weight](../../moments/finite-probability-moments-least-squares-and-mod/expectation.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Interior of a subset](../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Convergence of the normalized two-point Ising spinor on isoradial graphs](normalized-two-point-ising-spinor-on-isoradial-graphs.md)

## Sources

- D. Chelkak, K. Izyurov, and R. Mahfouf, *Universality of spin correlations in the Ising model on isoradial graphs*, Ann. Probab. 51 (2023), 840–898, [arXiv:2104.12858v1](https://arxiv.org/abs/2104.12858v1), Eq. (4.20), Corollary 4.11 and the logarithmic form at the start of the proof of Corollary 4.12, pp. 35–36 of the authors' version.
