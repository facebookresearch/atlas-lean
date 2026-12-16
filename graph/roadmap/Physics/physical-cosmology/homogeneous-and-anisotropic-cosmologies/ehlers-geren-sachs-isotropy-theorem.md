# Ehlers–Geren–Sachs isotropy theorem

If every member of a geodesic, expanding family of observers sees an exactly isotropic distribution of freely streaming radiation, the spacetime is locally a Friedmann–Lemaître–Robertson–Walker (FLRW) model.

Setting: $(M,g)$ is a smooth, connected, time-oriented four-dimensional Lorentzian manifold of signature $(-,+,+,+)$, in units $c = 8\pi G = 1$, satisfying

$$
G_{ab} + \Lambda g_{ab} = T^{\mathrm{rad}}_{ab} + T^{\mathrm{m}}_{ab}, \qquad \Lambda \in \mathbb{R}.
$$

The radiation is a collisionless gas of massless particles with non-negative distribution function $f$ on the future null mass shell $P^+ \subset TM$, so $f$ is constant along the geodesic spray $\mathcal{L}$ (Liouville–Vlasov equation $\mathcal{L} f = 0$) and $T^{\mathrm{rad}}_{ab}(x) = \int_{P^+_x} f\, p_a p_b\, d\pi_x$ with $d\pi_x$ the invariant fibre measure. The other matter is separately conserved dust $T^{\mathrm{m}}_{ab} = \rho_{\mathrm{m}} u_a u_b$, $\rho_{\mathrm{m}} \ge 0$, where $u$ is a unit future-directed timelike vector field with acceleration $\dot u_a = u^b\nabla_b u_a$, expansion $\theta = \nabla_a u^a$, shear $\sigma_{ab}$ and vorticity $\omega_{ab}$; $D_a$ is the derivative projected orthogonally to $u$ and $E = -g(u,p)$ is the photon energy measured by $u$.

**Theorem (Ehlers–Geren–Sachs 1968).** Let $U \subset M$ be open and connected and assume on $U$: (i) $f(x,p) = F(x,E)$ depends on the momentum only through $E$; (ii) the radiation energy density $\rho_{\mathrm{rad}} = T^{\mathrm{rad}}_{ab}u^a u^b$ is positive and finite; (iii) $\dot u_a = 0$ (automatic if $\rho_{\mathrm{m}} > 0$); (iv) $\theta > 0$. Then on $U$ one has $\sigma_{ab} = 0$, $\omega_{ab} = 0$, $D_a\theta = 0$, $D_a\rho_{\mathrm{rad}} = D_a\rho_{\mathrm{m}} = 0$, the Weyl tensor vanishes, and every point of $U$ has a neighbourhood isometric to an open subset of an FLRW spacetime $-dt^2 + a(t)^2\gamma_K$, with $\gamma_K$ of constant sectional curvature $K$ and $u = \partial_t$.

## Depends on

- [Einstein's equation with matter](../general-relativity-foundations/einstein-equation-with-matter.md)
- [Geodesic motion and proper time](../general-relativity-foundations/geodesic-motion-proper-time.md)
- [Liouville's theorem for Hamiltonian flows](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)

## Proof depends on

- [Contracted Bianchi identity and conservation](../general-relativity-foundations/contracted-bianchi-conservation.md)
- [Liouville's theorem for Hamiltonian flows](../../classical-mechanics/hamiltonian-and-lagrangian-mechanics/liouville-theorem-for-hamiltonian-flows.md)
- [FLRW spacetimes are conformally flat](../../relativity-and-mathematical-physics/conformal-infinity-and-cosmology/flrw-conformally-flat.md)

## Expansion

1. Define $P^+$, the spray $\mathcal{L}$, the fibre measure and the moments $N^a = \int f p^a\, d\pi$ and $T^{\mathrm{rad}}_{ab}$; prove $\nabla_a N^a = 0$ and $\nabla^a T^{\mathrm{rad}}_{ab} = 0$ from $\mathcal{L} f = 0$.
2. Set up the $1+3$ covariant decomposition relative to $u$: kinematic quantities, electric and magnetic Weyl parts $E_{ab}$ and $H_{ab}$, and the Raychaudhuri, shear-propagation and constraint equations.
3. Write $p^a = E(u^a + e^a)$ with $e$ a unit vector orthogonal to $u$ and show that along null geodesics

    $$
    \frac{dE}{d\lambda} = -E^2\Big(\tfrac13\theta + \sigma_{ab}e^a e^b + \dot u_a e^a\Big).
    $$

4. Substitute $f = F(x,E)$ into $\mathcal{L} f = 0$ and separate the angular harmonics $\ell = 0, 1, 2$ in $e$:

    $$
    u^a\nabla_a F = \tfrac13\theta E\,\partial_E F, \qquad D_a F = \dot u_a E\,\partial_E F, \qquad \sigma_{ab} E\,\partial_E F = 0.
    $$

5. Use $0 < \rho_{\mathrm{rad}} = 4\pi\int_0^\infty F E^3\, dE < \infty$ to show $\partial_E F \not\equiv 0$, hence $\sigma_{ab} = 0$.
6. With $\dot u_a = 0$ get $D_a F = 0$; the commutator $D_{[a}D_{b]}F$, proportional to $\omega_{ab}\, u^c\nabla_c F$, and $\theta > 0$ give $\omega_{ab} = 0$; applying $D_a$ to the $\ell = 0$ equation gives $D_a\theta = 0$.
7. Deduce $E_{ab} = 0$ from shear propagation, $H_{ab} = 0$ from the curl-of-shear constraint, and $D_a\rho = 0$ from the divergence constraint on $E_{ab}$.
8. Show that a shear-free, irrotational, geodesic congruence with homogeneous expansion and density in a conformally flat spacetime gives a local FLRW form of the metric.

## Sources

- J. Ehlers, P. Geren and R. K. Sachs, "Isotropic solutions of the Einstein–Liouville equations", Journal of Mathematical Physics 9 (1968), 1344–1349. DOI: 10.1063/1.1664720. Main theorem.
- G. F. R. Ellis, R. Maartens and M. A. H. MacCallum, Relativistic Cosmology, Cambridge University Press, 2012. ISBN 978-0-521-38115-4. Covariant kinetic-theory treatment of the EGS theorem.
