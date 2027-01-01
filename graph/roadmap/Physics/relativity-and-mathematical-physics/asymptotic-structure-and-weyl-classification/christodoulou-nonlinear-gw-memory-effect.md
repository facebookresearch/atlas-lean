# Christodoulou nonlinear gravitational-wave memory

A burst of gravitational radiation can leave freely falling test masses near future null infinity with a permanent relative displacement. Christodoulou showed that this memory has a nonlinear contribution sourced by the energy carried off by the gravitational waves themselves, of the same order as the linear contributions. The memory is nonzero precisely when the change of the mass aspect plus the radiated energy per unit solid angle, both as defined below, has a nonzero spherical-harmonic component of degree $\ell \ge 2$; a pure dipole pattern gives none.

Setting: Geometrized units $G = c = 1$. Use the Bondi–Sachs coordinates of the mass-loss formula, with shear $C_{AB}(u, x^C)$, news $N_{AB} = \partial_u C_{AB}$ and mass aspect $M(u, x^A)$ on future null infinity $\mathcal{I}^+ \cong \mathbb{R} \times S^2$, with $(S^2, q_{AB})$ the unit round sphere, $D_A$ its connection and $D^2 = D^A D_A$. Let $(\mathcal{M}, g)$ be a vacuum spacetime arising from asymptotically flat initial data satisfying the hypotheses of the Christodoulou–Klainerman global nonlinear stability theorem. Such spacetimes need not admit the Bondi–Sachs expansion with the fall-off of the mass-loss formula; instead $C_{AB}$, $N_{AB}$ and $M$ denote the limits at future null infinity, along the outgoing null cones of the Christodoulou–Klainerman foliation, of the suitably rescaled shear, its $u$-derivative and the mass aspect function. Christodoulou and Klainerman show that these limits exist on a complete $\mathcal{I}^+ \cong \mathbb{R} \times S^2$, satisfy the mass-aspect evolution law of the mass-loss formula, and have limits as $u \to \pm\infty$. Define the memory and the rescaled radiated energy per unit solid angle (equal to $4\pi$ times the energy radiated per unit solid angle, since $m_B = \frac{1}{4\pi}\oint M\, d\Omega$)

$$\Delta C_{AB} = \lim_{u \to +\infty} C_{AB} - \lim_{u \to -\infty} C_{AB}, \qquad \mathcal{F}(x^A) = \frac{1}{8} \int_{-\infty}^{\infty} N_{AB} N^{AB}\, du,$$

and let $\Delta M$ be the corresponding change of the mass aspect.

**Theorem (Christodoulou 1991).** For such spacetimes the memory $\Delta C_{AB}$ exists and is of electric parity: $\Delta C_{AB} = \left(2 D_A D_B - q_{AB} D^2\right) \Phi$ for a function $\Phi$ on $S^2$ with no spherical-harmonic components of degree $\ell \le 1$. The potential $\Phi$ is the unique such solution of

$$\frac{1}{4} D^2 \left(D^2 + 2\right) \Phi = \Delta M + \mathcal{F},$$

whose right-hand side has vanishing $\ell \le 1$ components by Bondi energy-momentum balance. The contribution of $\mathcal{F}$ is the nonlinear memory: even when $\Delta M$ has no components with $\ell \ge 2$, the memory is nonzero whenever the angular distribution $\mathcal{F}$ of radiated energy has a nonzero component with $\ell \ge 2$. For test masses at large distance $r$ in directions near $x^A$ the memory produces a permanent relative displacement proportional to $\Delta C_{AB}/r$.

## Depends on

- [Bondi–Sachs mass-loss formula](../relativistic-fields-and-black-hole-mechanics/bondi-sachs-mass-loss-formula.md)
- [Christodoulou–Klainerman stability of Minkowski space](../positive-mass-and-black-hole-stability/christodoulou-klainerman-minkowski-stability.md)
- [Plane gravitational waves in linearized gravity](../../physical-cosmology/plane-gravitational-waves-in-linearized-gravity.md)
- [Geodesic motion and proper time](../../physical-cosmology/general-relativity-foundations/geodesic-motion-proper-time.md)

## Proof depends on

- [Bondi–Sachs mass-loss formula](../relativistic-fields-and-black-hole-mechanics/bondi-sachs-mass-loss-formula.md)
- [Christodoulou–Klainerman stability of Minkowski space](../positive-mass-and-black-hole-stability/christodoulou-klainerman-minkowski-stability.md)

## Expansion

1. From the Christodoulou–Klainerman decay estimates, extract the existence of the limits of $C_{AB}$ and $M$ as $u \to \pm\infty$ and the integrability of $N_{AB} N^{AB}$ in $u$.
2. Integrate the mass-aspect evolution law $\partial_u M = -\frac{1}{8} N_{AB} N^{AB} + \frac{1}{4} D_A D_B N^{AB}$ over $u \in \mathbb{R}$ to get $\frac{1}{4} D^A D^B \Delta C_{AB} = \Delta M + \mathcal{F}$.
3. Hodge-decompose symmetric trace-free tensors on $S^2$ as $\left(2 D_A D_B - q_{AB} D^2\right)\Phi + \epsilon_{C(A} D_{B)} D^C \Psi$ and show that the magnetic potential of $\Delta C_{AB}$ vanishes, using the decay of the magnetic part of the Weyl curvature at both ends.
4. Prove the identity $D^A D^B \left(2 D_A D_B - q_{AB} D^2\right)\Phi = D^2 (D^2 + 2) \Phi$ on the unit sphere, using $R_{AB} = q_{AB}$.
5. Show that $D^2(D^2 + 2)$ is invertible on functions orthogonal to the $\ell \le 1$ harmonics, and that the $\ell \le 1$ components of $\Delta M + \mathcal{F}$ vanish by the balance laws for Bondi energy-momentum.
6. Compute the geodesic deviation of nearby freely falling observers near $\mathcal{I}^+$ to relate $\Delta C_{AB}/r$ to their permanent displacement.

## Sources

- D. Christodoulou, *Nonlinear nature of gravitation and gravitational-wave experiments*, Physical Review Letters **67**, 1486–1489 (1991). doi:10.1103/PhysRevLett.67.1486. The nonlinear memory effect and the formula expressing the permanent displacement in terms of the radiated energy per unit solid angle.
- L. Bieri, *Answering the parity question for gravitational wave memory*, Physical Review D **98** (12), 124038 (2018). doi:10.1103/PhysRevD.98.124038. Proof that vacuum gravitational-wave memory in asymptotically flat spacetimes, including those of the Christodoulou–Klainerman class, is of purely electric parity.
- H. Bondi, M. G. J. van der Burg, A. W. K. Metzner, *Gravitational waves in general relativity. VII. Waves from axi-symmetric isolated systems*, Proceedings of the Royal Society of London A **269** (1336), 21–52 (1962). doi:10.1098/rspa.1962.0161. The mass-aspect evolution law integrated in the proof.
- R. K. Sachs, *Gravitational waves in general relativity. VIII. Waves in asymptotically flat space-time*, Proceedings of the Royal Society of London A **270** (1340), 103–126 (1962). doi:10.1098/rspa.1962.0206. Bondi–Sachs expansion without symmetry assumptions.
