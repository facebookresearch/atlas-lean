# Recovering the subgrade modulus from interior deflection

Let $E,h,k,P>0$ and $-1<\nu<1/2$. Model a homogeneous isotropic pavement slab as an infinite classical thin plate in static equilibrium. Here $E$ is Young’s modulus, $h$ the uniform thickness, $\nu$ Poisson’s ratio and $k$ the constant of proportionality between downward deflection and upward reaction per unit area. A single downward point load has magnitude $P$.

Assume the two scalar inputs for the radius of relative stiffness $\ell$ and the deflection $z_i$ at the load:

$$
\ell=\sqrt{\sqrt{\frac{Eh^3}{12(1-\nu^2)k}}},\qquad
z_i=\frac{P}{8k\ell^2}.
$$

Then $z_i>0$, and the subgrade modulus is recovered by

$$
k=\frac{12(1-\nu^2)}{Eh^3}\left(\frac{P}{8z_i}\right)^2.
$$

The input is the model value for zero contact radius, not an arbitrary measured deflection.

## Depends on

- [Radius of relative stiffness of a pavement slab](pavement-radius-of-relative-stiffness.md)
- [Westergaard’s interior point-load deflection](interior-point-load-on-a-pavement-slab.md)

## Proof depends on

- [Inverting the scalar point-load law](invert-the-point-load-law.md)

## Related results

- [A point load on an infinite plate with local elastic support](infinite-plate-under-a-point-load.md): for rigidity $D=Eh^3/(12(1-\nu^2))$, this addresses the centre value under an explicit equation on the plane. The scalar inversion above takes that value as an input.

## Expansion

Check the model conventions in Case II and equations (1) and (14) against the cited paper. For a finite slab, specify the boundary conditions and quantify the effect of the distance from the load to each edge. The infinite-plane equation alone gives no finite-slab error bound.

## Sources

- H. M. Westergaard, *Stresses in concrete pavements computed by theoretical analysis*, Public Roads 7 (April 1926), no. 2, pp. 25–35, p. 25, equation (1) and Case II, and p. 33, equations (14), (17) and (18).
- The identity for $(k\ell^2)^2$, positivity and the displayed inverse are derived here from the two assumed inputs.
