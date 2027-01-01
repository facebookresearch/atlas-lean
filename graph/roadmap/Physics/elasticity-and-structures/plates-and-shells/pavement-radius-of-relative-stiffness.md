# Radius of relative stiffness of a pavement slab

Consider a homogeneous isotropic pavement slab in static equilibrium. Assume classical thin-plate bending on an infinite plane, with uniform thickness $h>0$, Young’s modulus $E>0$ and Poisson’s ratio $-1<\nu<1/2$. A downward deflection $z$ produces an upward reaction per unit area $kz$ at the same point, with constant $k>0$.

As the first scalar input to this model, define the **radius of relative stiffness** $\ell$ by the positive fourth root

$$
\ell=\sqrt{\sqrt{\frac{Eh^3}{12(1-\nu^2)k}}}.
$$

Here $k$ is a pressure per unit deflection, not the Young’s modulus. This definition fixes the length convention used in the model.

## Depends on

- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md), used twice to take the positive fourth root.
- Real material and geometric parameters with the constant local support law specified above.

## Proof depends on

None; this is a definition.

## Related results

- [Bulk and shear moduli from Young's modulus and Poisson's ratio](../isotropic-elastic-energy/bulk-and-shear-moduli-from-young-s-modulus-and-poisson-s-ratio.md), for the elastic material parameters.
- [Winkler contact pressure under a rigid footing](../rigid-footing-on-a-winkler-foundation/footing-pressure.md), for the distinct case of a rigid footing with affine settlement.

## Sources

- H. M. Westergaard, [*Stresses in concrete pavements computed by theoretical analysis*](https://libfiles.clemson.edu/image.php?oid=OPN_NS:9121C99C40876271ED74642A2878D9E4&bid=20210625120234&t=download&f=publicroads07offi), *Public Roads* **7** (April 1926), no. 2, 25–35, discussion of ordinary slab theory by Figure 11; p. 25, the subgrade assumptions, equation (1) and Case II.
