# Westergaard’s interior point-load deflection

Consider a homogeneous isotropic pavement slab in static equilibrium. Assume classical thin-plate bending on an infinite plane, with uniform thickness $h>0$, Young’s modulus $E>0$ and Poisson’s ratio $-1<\nu<1/2$. A downward deflection $z$ produces an upward reaction per unit area $kz$ at the same point, with constant $k>0$.

Apply a single downward point load $P>0$ in the interior loading model, with zero contact radius. For the radius of relative stiffness $\ell$, **assume** the following scalar input for the downward deflection at the load:

$$
z_i=\frac{P}{8k\ell^2}.
$$

This defines $z_i$ for the calculation. It does not assert a solution of a plate equation or an approximation for a finite slab.

## Depends on

- [Radius of relative stiffness of a pavement slab](pavement-radius-of-relative-stiffness.md)
- A single static load in the slab interior, with no other applied load or edge correction.

## Proof depends on

None; this is a definition.

## Related results

- [Infinite beam on a Winkler foundation under a point load](../beams-and-columns/infinite-beam-on-a-winkler-foundation-under-a-point-load.md), for the one-dimensional problem rather than a slab.

## Sources

- H. M. Westergaard, [*Stresses in concrete pavements computed by theoretical analysis*](https://libfiles.clemson.edu/image.php?oid=OPN_NS:9121C99C40876271ED74642A2878D9E4&bid=20210625120234&t=download&f=publicroads07offi), *Public Roads* **7** (April 1926), no. 2, 25–35, discussion of ordinary slab theory by Figure 11; pp. 25–26, Case II and the single-load assumption; Figure 4 on p. 27; p. 33, Case II, equation (14) at $a=0$.
