# Endpoint velocities and cost of a planar transfer

Fix a gravitational parameter $\mu>0$ and radii $0<r_1<r_2$. Consider any coplanar two-impulse transfer between concentric circular orbits of these radii with the same sense of revolution. For $i=1,2$, write $p_i$ for the position relative to the center at time $t_i$. Let $v_1$ be the velocity just after the first impulse and $v_2$ the velocity just before the second. The coast is collision-free, with $t_1<t_2$. There is no sign restriction on its energy or angular momentum.

At each endpoint let $e_i=p_i/r_i$ and let $f_i$ be the unit tangent in the direction of the circular motion. Put $c=\sqrt{\mu/r_1}$ and $R=r_2/r_1$. Define the signed components $x,y,z,w$ by

$$
v_1=c(xe_1+yf_1),\qquad v_2=c(ze_2+wf_2).
$$

The arrival components satisfy

$$
w=\frac{y}{R},\qquad
z^2=W=x^2+(1-R^{-2})y^2-2(1-R^{-1})\ge 0.
$$

Here $W$ is the squared radial component at arrival in these units. The total impulse cost $\Delta v$ satisfies

$$
\frac{\Delta v}{c}
=\sqrt{x^2+(y-1)^2}
 +\sqrt{W+(R^{-1/2}-y/R)^2}.
$$

The signed transverse velocity changes from $c$ to $cy$ at departure, so the signed transverse impulse is $c(y-1)$. These identities hold for both signs of the arrival radial velocity.

## Depends on

- [Two-impulse cost between coplanar circles](two-impulse-cost-between-coplanar-circles.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Energy and angular momentum of a planar Kepler arc](energy-and-angular-momentum-of-a-planar-kepler-arc.md)
- [Speed on a circular orbit](../norm-vel-sq.md)

## Sources

- [Xie, Zhang and Xu, §II, (1)–(7)](README.md#sources)
