# Spherical averages for unit-speed Maxwell fields

Let $E$ and $B$ be smooth source-free Maxwell fields on all of $\mathbb R^3$ with wave speed normalized to $c=1$. Write $E_0=E(\cdot,0)$ and $B_0=B(\cdot,0)$. These initial fields are divergence-free. Their initial time derivatives are fixed by the other field:

$$
 \partial_t E(\cdot,0)=\nabla\times B_0,\qquad
 \partial_t B(\cdot,0)=-\nabla\times E_0.
$$

For $x\in\mathbb R^3$ and $t>0$, write $S(x,t)=\{y:|y-x|=t\}$ and let $dS_y$ be surface area. Then

$$
 E(x,t)=\frac1{4\pi t^2}\int_{S(x,t)}
 \bigl(E_0(y)+D E_0(y)[y-x]+t\,(\nabla\times B_0)(y)\bigr)\,dS_y,
$$

$$
 B(x,t)=\frac1{4\pi t^2}\int_{S(x,t)}
 \bigl(B_0(y)+D B_0(y)[y-x]-t\,(\nabla\times E_0)(y)\bigr)\,dS_y.
$$

Here $D F(y)[y-x]$ is the spatial derivative of the initial vector field $F$ at $y$ applied to $y-x$. Both averages are taken componentwise.

## Depends on

- [Source-free vacuum Maxwell equations for fields on space and time](../electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/source-free-vacuum-maxwell-fields.md)
- [Curl from coordinate derivatives](../electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-curl.md)
- [Divergence from coordinate derivatives](../electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-divergence.md)
- [Euclidean three-space](../../../Analysis/potential-theory/harmonic-extension-to-a-half-space/r3.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Proof depends on

- [Source-free fields in a homogeneous medium obey the wave or telegraph equation](../electromagnetic-radiation-foundations/wave-and-telegraph-equations-in-a-homogeneous-medium.md): with $\epsilon=\mu=1$ and $\sigma=0$, each Cartesian component of $E$ and $B$ solves the unit-speed wave equation, so the scalar Kirchhoff formula applies componentwise.
- [Kirchhoff's formula for the three-dimensional unit-speed wave equation](kirchhoff-formula-in-three-dimensions.md): apply the scalar formula to each Cartesian component, taking the initial position from $E_0$ or $B_0$ and the initial velocity from $\nabla\times B_0$ or $-\nabla\times E_0$, respectively.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [Chapter 1, p. 4](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=7) (source-free system and component wave equations); [§6.8, p. 191](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=194) (divergence constraints and both initial time derivatives); [§6.8, p. 192](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=195) (paired field averages, specialized here to $c=1$). See [§6.4, (6.16), p. 180](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=183) for the scalar formula in this normalization.
