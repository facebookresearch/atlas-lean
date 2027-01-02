# The unsteady Bernoulli equation for potential flow

Consider a classical three-dimensional Euler flow of an inviscid incompressible liquid with constant density $\rho>0$. Write $p$ for pressure and $-\nabla\Omega$ for the body force per unit mass, with single-valued potential $\Omega$. Let $u$ be the irrotational velocity field.

For a time interval $I$, let $D$ be a connected open fluid region on which a single-valued potential $\phi$ with $u=\nabla\phi$ is given throughout $I$. For cyclic flow, take $D$ to be a supplied connected open cut domain carrying one such branch throughout $I$. Assume $p$ and $\Omega$ are spatially differentiable, $u$ is finite and continuous with finite first spatial derivatives, and the mixed derivatives of $\phi$ in space and time commute.

Writing $q=|u|$ for speed, there is a function $F:I\to\mathbb R$ such that for every $t\in I$ and every point in $D$,

$$
\frac{\partial\phi}{\partial t}+\frac{q^2}{2}+\frac{p}{\rho}+\Omega=F(t).
$$

## Depends on

- [Euclidean curl](../rotational-fluid-motion/euclidean-curl.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [Constancy on an open preconnected set when the derivative vanishes](../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/is-const-of-mfderiv-eq-zero-2.md)

## Remarks

The source's claims beyond the statement above. For irrotational motion a simply connected region admits a single-valued potential (Lamb, Art. 35, (1)–(2), p. 37). In Lamb's finitely connected setting, cuts give a single-valued branch whose jumps are signed circulations (Arts. 47–50, pp. 49–52, especially Art. 48, p. 50 and Art. 50, (2), p. 51). These periods stay fixed under the hypotheses of [Kelvin's circulation theorem](../rotational-fluid-motion/kelvin-s-circulation-theorem.md) (Art. 33, (2)–(3), p. 36 and Art. 50, p. 52). Tong applies the gravity case at atmospheric pressure in the [water-wave boundary condition](../../free-boundary-water-waves/hamiltonian-and-well-posedness/incompressible-euler-free-boundary-water-waves.md) (§4.1.2, (4.7), p. 115).

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Arts. 4 and 6, (2), pp. 3–4; Art. 17, (1), pp. 17–18; Art. 20, (3) and (5), p. 19 and the discussion after (6), p. 20; Arts. 33, 35 and 47–50 as above.
- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf), University of Cambridge lecture notes, PDF dated 10 June 2026, §4.1.2, pp. 113–115, bulk equation just before (4.7) and its surface restriction (constant density under gravity).
