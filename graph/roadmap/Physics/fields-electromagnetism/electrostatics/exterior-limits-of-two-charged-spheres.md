# Exterior limits for a pair of charged spheres

Take the sphere $\Sigma=\{y\in\mathbb R^3:|y|=R\}$ of radius $R>0$ centered at the origin, with outward normal $n(y)=y/R$ and constant surface density $g=1$. The full tangential trace of $dn$ is $H=2/R$. For $\varepsilon>0$ the parallel sphere has radius $R+\varepsilon$ and area factor $J_\varepsilon=(1+\varepsilon/R)^2$.

Use the potential kernel $1/(4\pi|x-y|)$ integrated against surface charge at $y$. Put density $-1/\varepsilon$ on the inner sphere. Let $U_{0,\varepsilon}$ and $U_{1,\varepsilon}$ be the total potentials for outer densities $1/(\varepsilon J_\varepsilon)$ and $1/\varepsilon$, respectively. For every fixed $x$ with $|x|>R$, taking $0<\varepsilon<|x|-R$ gives

$$
\lim_{\varepsilon\downarrow0} U_{0,\varepsilon}(x)=0,\qquad
\lim_{\varepsilon\downarrow0} U_{1,\varepsilon}(x)=\frac{2R}{|x|}.
$$

These exterior limits make no assertion at $|x|=R$.

## Depends on

- [Transporting charge or copying density in a double-layer limit](two-limits-of-parallel-charge-layers.md)

## Proof depends on

- [A constant double layer vanishes outside the region](constant-double-layer-in-the-exterior.md)
- [Reading principal curvatures from second-order contact](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/quadratic-contact.md)
- [Newton's shell theorem](../../classical-mechanics/gravitation-and-orbits/newtonian-potential-of-a-point-mass/shell-theorem.md)
- [First fundamental form of an embedded surface](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/first-fundamental-form-of-a-surface.md)

## Expansion

Verify the outward curvature sign and the conversion from the uniform probability measure in the shell theorem to the sphere's area measure. Check the Coulomb normalization when evaluating the extra single layer.

## Sources

This result is derived here. See the [comparison theorem](two-limits-of-parallel-charge-layers.md#sources) for the source of the layer conventions.
