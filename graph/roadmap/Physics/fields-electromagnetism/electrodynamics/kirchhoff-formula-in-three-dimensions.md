# Kirchhoff's formula for the three-dimensional unit-speed wave equation

**Theorem (Kinnunen, §6.4, (6.16), p. 180).** Let $u:\mathbb R^3\times[0,\infty)\to\mathbb R$ be smooth and satisfy $\partial_t^2u=\Delta_x u$ for positive times, where $\Delta_x$ is the spatial Laplacian. Set $g(y)=u(y,0)$ and $h(y)=\partial_t u(y,0)$. For $x\in\mathbb R^3$ and $t>0$, let $S(x,t)=\{y\in\mathbb R^3:|y-x|=t\}$ and let $dS_y$ denote surface area on this sphere. Then

$$
u(x,t)=\frac{1}{4\pi t^2}\int_{S(x,t)}\bigl(g(y)+Dg(y)[y-x]+t\,h(y)\bigr)\,dS_y,
$$

where $Dg(y)[y-x]$ denotes the spatial derivative of $g$ at $y$ applied to $y-x$, equivalently $\nabla g(y)\cdot(y-x)$.

## Depends on

- [Euclidean three-space](../../../Analysis/potential-theory/harmonic-extension-to-a-half-space/r3.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§6.4, (6.16), p. 180](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=183).
