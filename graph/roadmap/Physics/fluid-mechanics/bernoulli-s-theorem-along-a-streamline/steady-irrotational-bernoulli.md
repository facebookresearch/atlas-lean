# One Bernoulli constant for steady irrotational flow

Let $u$ be a steady velocity field ($\partial_t u=0$) in a connected open region of three-dimensional space. Suppose the flow is a classical solution of the inviscid Euler equations with pressure $p$ and conservative body force $-\nabla\Omega$ per unit mass. Take $\Omega$ single-valued, $p$ and $\Omega$ spatially differentiable, and $u$ continuous and finite with finite first spatial derivatives. The positive density $\rho$ is constant or depends only on pressure. Choose a primitive $H$ with $H'(p)=1/\rho(p)$.

If the flow is irrotational, $\nabla\times u=0$ everywhere, then at any fixed time there is one number $C$ such that

$$
H(p(x))+\tfrac12|u(x)|^2+\Omega(x)=C
$$

for every point $x$ in the region, even for points on different streamlines.

## Depends on

- [Euclidean curl](../rotational-fluid-motion/euclidean-curl.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [Bernoulli surfaces in steady flow](bernoulli-surfaces.md)
- [Constancy on an open preconnected set when the derivative vanishes](../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/is-const-of-mfderiv-eq-zero-2.md)

## Remarks

The source's claims beyond the statement above. Without irrotationality the [constant along a streamline](bernoulli-along-streamline.md) need not be common to all streamlines (Lamb, Art. 21, p. 21, after (4)); see [solid-body rotation](../laminar-flow-ports/rot-head-differs-across-streamlines.md).

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Arts. 4 and 6, (2), pp. 3–4; Art. 20, (3), p. 19; Art. 21, (1)–(4), pp. 20–21; Art. 165, (1)–(3), pp. 243–244.
- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf), University of Cambridge lecture notes, PDF dated 10 June 2026, §2.1.4, (2.9)–(2.10) and (2.12), pp. 18–19; §2.2.1, p. 29, irrotational case (constant density).
