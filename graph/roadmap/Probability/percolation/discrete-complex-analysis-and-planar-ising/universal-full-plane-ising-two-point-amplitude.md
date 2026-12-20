# Universal full-plane critical Ising two-point amplitude on isoradial graphs

The large-distance critical two-point function has the same amplitude and exponent on all isoradial lattices with a common angle bound; there is no site-dependent amplitude.

Fix $\eta\in(0,\pi/4]$ and let $\Lambda$ be an infinite plane isoradial lattice of mesh $1$ satisfying the bounded-angles condition with parameter $\eta$. Use spins on faces and critical couplings $e^{-2\beta J_e}=\tan(\theta_e/2)$ where $\theta_e$ is the rhombus half-angle at the primal endpoints of $e$. Let $u,w$ be two face centers. Write $\mathbb E_\Lambda[\sigma_u\sigma_w]$ for the limit of the finite-volume two-point expectations in increasing finite domains exhausting $\Lambda$, keeping the lattice and critical temperature fixed. Free and wired boundary conditions give the same full-plane two-point limit at criticality. With $C_\sigma=2^{1/6}\exp\bigl(\tfrac32\zeta'(-1)\bigr)$, where $\zeta$ is the Riemann zeta function,

$$
\mathbb E_\Lambda[\sigma_u\sigma_w]\sim C_\sigma^2|u-w|^{-1/4}\qquad (|u-w|\to\infty).
$$

The relative error tends to zero uniformly over the lattices with this fixed angle bound and over such pairs of sites, with no restriction on the direction of $u-w$. Here $\zeta'(-1)$ is the derivative at $-1$ of the analytic continuation of the zeta Dirichlet series, not a derivative of the series evaluated there.

## Expansion

State the fixed-lattice thermodynamic limit of the critical two-point function, the exact square-lattice normalization, uniform finite-volume comparison with full-plane correlations via FK-Ising circuits, and uniform comparison on rectangular lattices and on star-extended boxes. Distinguish the geometric star extension from a local Ising star–triangle identity.

## Depends on

- [Isoradial graph and rhombic lattice](isoradial-graph-and-rhombic-lattice.md)
- [Gibbs probability of an Ising configuration](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-prob.md)
- [Expectation under a finite weight](../../moments/finite-probability-moments-least-squares-and-mod/expectation.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): for $\zeta'(-1)$, specialize to the complex derivative.
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Star extension of a finite box in an isoradial lattice](star-extension-of-an-isoradial-box.md)
- [Ratios of wired Ising two-point functions on isoradial graphs](isoradial-ising-two-point-correlation-ratios.md)

## Sources

- D. Chelkak, K. Izyurov, and R. Mahfouf, *Universality of spin correlations in the Ising model on isoradial graphs*, Ann. Probab. 51 (2023), 840–898, [arXiv:2104.12858v1](https://arxiv.org/abs/2104.12858v1), §1.2 for critical weights and the thermodynamic limit after Remark 1.2, §2.3 for the critical full-plane limit via FK-Ising connectivity and Eq. (2.10) for finite-volume comparison; Theorem 1.1 at $m=0$, Remark 1.2, and Theorem 4.13, Eq. (4.24), pp. 3–4, 13 and 36–38 of the authors' version.
- NIST, [*Handbook of Mathematical Functions*, §25.2(i), Eq. (25.2.1)](https://dlmf.nist.gov/25.2.i), for the Dirichlet-series definition and analytic continuation of $\zeta$.
