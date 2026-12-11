# Ratios of wired Ising two-point functions on isoradial graphs

Ratios of two wired critical spin correlations converge to the corresponding continuum ratios without a lattice normalization constant.

Let $\Omega$ be a bounded simply connected planar domain with $C^1$ boundary and let $\Omega_\delta$ be critical isoradial approximations with a common bounded-angles parameter and boundary Hausdorff error $O(\delta)$, as in the [two-point spinor theorem](normalized-two-point-ising-spinor-on-isoradial-graphs.md). Use wired boundary conditions. For $a,b\in\Omega$ with $a\ne b$, write $S_\Omega^{\mathrm w}(a,b)$ for the continuum two-point function of Eq. (4.21): it is the exponential of a primitive of the real differential

$$
\operatorname{Re}\bigl(A_\Omega(a,b)\,da+A_\Omega(b,a)\,db\bigr),
$$

normalized by $S_\Omega^{\mathrm w}(a,b)\sim |a-b|^{-1/4}$ as $b\to a$. Here $A_\Omega$ is the coefficient defined in the [local logarithmic derivative](critical-ising-two-point-logarithmic-derivative.md).

For pairs $(u,w)$ and $(u',w')$, represented by face centers in the discrete domains tending to these points,

$$
\frac{\mathbb E_{\Omega_\delta}^{\mathrm w}[\sigma_{u'}\sigma_{w'}]}{\mathbb E_{\Omega_\delta}^{\mathrm w}[\sigma_u\sigma_w]}
\longrightarrow \frac{S_\Omega^{\mathrm w}(u',w')}{S_\Omega^{\mathrm w}(u,w)}.
$$

The convergence is uniform if all four positions stay a fixed distance $\rho>0$ from $\partial\Omega$ and the distances within the two pairs are at least $\rho$. No separation between the two pairs is required.

## Expansion

State the closedness and periods of the real logarithmic differential on the configuration space, and the path approximation and uniform error estimates needed for integrating the lattice increments on separated configurations.

## Depends on

- [Convergence of the normalized two-point Ising spinor on isoradial graphs](normalized-two-point-ising-spinor-on-isoradial-graphs.md)
- [Local logarithmic derivative of the critical Ising two-point function](critical-ising-two-point-logarithmic-derivative.md)
- [Gibbs probability of an Ising configuration](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-prob.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Local logarithmic derivative of the critical Ising two-point function](critical-ising-two-point-logarithmic-derivative.md)

## Sources

- D. Chelkak, K. Izyurov, and R. Mahfouf, *Universality of spin correlations in the Ising model on isoradial graphs*, Ann. Probab. 51 (2023), 840–898, [arXiv:2104.12858v1](https://arxiv.org/abs/2104.12858v1), Eqs. (4.20)–(4.21) and Corollary 4.12, pp. 35–36 of the authors' version.
