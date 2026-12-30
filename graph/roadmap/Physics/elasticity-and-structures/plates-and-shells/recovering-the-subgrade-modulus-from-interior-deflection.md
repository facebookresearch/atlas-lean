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

- The positive square root of a positive real number is positive and squares to its argument (`Real.sqrt_pos` and `Real.sq_sqrt`).

## Expansion

Separate the scalar inversion from the plate problem. To justify the physical model, specify the linear plate equation, support law and condition at infinity. Relate the chosen radius convention to the plate rigidity and determine whether the solution has the assumed center value. For a finite slab, specify the boundary conditions and quantify when a load far from every edge permits the infinite-plate approximation.

## Sources

- H. M. Westergaard, [*Stresses in concrete pavements computed by theoretical analysis*](https://libfiles.clemson.edu/image.php?oid=OPN_NS:9121C99C40876271ED74642A2878D9E4&bid=20210625120234&t=download&f=publicroads07offi), *Public Roads* **7** (April 1926), no. 2, 25–35, discussion of ordinary slab theory by Figure 11; p. 25, equation (1) and Case II; p. 33, equation (14) for the interior deflection at $a=0$, (17) for $k\ell^2$ and (18) for recovery from that product.
- The identity for $(k\ell^2)^2$, positivity and the displayed inverse are derived here from the two assumed inputs.
