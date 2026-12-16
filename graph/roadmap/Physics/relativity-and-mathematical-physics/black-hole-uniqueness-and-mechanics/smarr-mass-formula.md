# Smarr's mass formula

The mass of a Kerr–Newman black hole is the sum $M=2\Omega_H J+\frac{\kappa A}{4\pi}+\Phi_H Q$ of rotational, horizon and electrostatic contributions; for general stationary vacuum black holes the same identity, without the charge term, follows from Komar integrals.

Setting: signature $(-,+,+,+)$, units $G=c=1$. For the Kerr–Newman black hole with mass $M$, specific angular momentum $a$ and charge $Q$, $a^2+Q^2\le M^2$, the angular momentum is $J=aM$ and the horizon quantities are

$$
r_\pm=M\pm\sqrt{M^2-a^2-Q^2},\quad A=4\pi(r_+^2+a^2),\quad \Omega_H=\frac{a}{r_+^2+a^2},\quad \kappa=\frac{r_+-r_-}{2(r_+^2+a^2)},\quad \Phi_H=\frac{Qr_+}{r_+^2+a^2},
$$

the horizon area, angular velocity, surface gravity and electrostatic potential.

**Theorem (Smarr 1973).** For every Kerr–Newman black hole,

$$
M=2\Omega_H J+\frac{\kappa A}{4\pi}+\Phi_H Q .
$$

More generally (Bardeen–Carter–Hawking 1973), for any stationary, axisymmetric, asymptotically flat vacuum black hole whose event horizon is a Killing horizon of $\xi=\partial_t+\Omega_H\partial_\phi$ with surface gravity $\kappa$ and cross-sectional area $A$, the Komar mass $M$ and Komar angular momentum $J$ satisfy $M=2\Omega_H J+\frac{\kappa A}{4\pi}$.

## Depends on

- [Kerr metric in Boyer–Lindquist coordinates](../../physical-cosmology/rotating-black-holes/kerr-metric-boyer-lindquist.md)
- [Kerr horizons and extremality](../../physical-cosmology/rotating-black-holes/kerr-horizons-and-extremality.md)
- [Bardeen–Carter–Hawking zeroth law of black hole mechanics](zeroth-law-of-black-hole-mechanics.md)

## Proof depends on

- [General first law of black hole mechanics and Wald's Noether-charge entropy](wald-first-law-and-noether-charge-entropy.md)
- [Contracted Bianchi identity and conservation](../../physical-cosmology/general-relativity-foundations/contracted-bianchi-conservation.md)

## Expansion

(1) Compute the Kerr–Newman horizon radius, area, angular velocity, surface gravity and electrostatic potential from the metric; (2) define the Komar integrals $M=-\frac{1}{8\pi}\oint_\infty\star d\mathbf{t}$ and $J=\frac{1}{16\pi}\oint_\infty\star d\boldsymbol{\phi}$ for the Killing one-forms $\mathbf{t}$, $\boldsymbol{\phi}$; (3) use $d\star d\mathbf{K}=2\star\mathrm{Ric}(K)$ and Stokes' theorem between a horizon cross-section and infinity, the bulk term vanishing in vacuum and producing $\Phi_H Q$ in electrovacuum; (4) evaluate the horizon Komar integral of $\xi$ as $\frac{\kappa A}{4\pi}$ using the zeroth law; (5) alternatively, derive the formula from the first law and Euler homogeneity: $M(\lambda^2A,\lambda^2J,\lambda Q)=\lambda M(A,J,Q)$ gives $M=2A\,\partial_AM+2J\,\partial_JM+Q\,\partial_QM$ with $\partial_AM=\frac{\kappa}{8\pi}$, $\partial_JM=\Omega_H$, $\partial_QM=\Phi_H$.

## Sources

- L. Smarr, Mass formula for Kerr black holes, Physical Review Letters 30 (1973), 71–73, doi:10.1103/PhysRevLett.30.71.
- J. M. Bardeen, B. Carter and S. W. Hawking, The four laws of black hole mechanics, Communications in Mathematical Physics 31 (1973), 161–170, doi:10.1007/BF01645742.
