# Smooth signed tangency branches on the exterior of a circle

Fix a circle $D$ of center $a$ and radius $r>0$ in an oriented Euclidean
plane. Let $J$ be the positive quarter-turn on vectors and $\omega$ the
oriented area form, with $\omega(v,Jv)=|v|^2$. Put $E=\{x:|x-a|>r\}$.

For $x\in E$, write $v=x-a$ and $d=|v|$. For each sign
$\varepsilon\in\{+1,-1\}$, the unique contact $t$ satisfying

$$
|t-a|=r,\qquad \langle x-t,t-a\rangle=0,\qquad
\varepsilon\,\omega(t-x,a-x)>0
$$

is

$$
T_\varepsilon(x)=a+\frac{r^2v+\varepsilon r\sqrt{d^2-r^2}\,Jv}{d^2}.
$$

These are exactly the two points of tangency from $x$ to $D$. At each
contact the equations $|t-a|^2=r^2$ and $\langle x-t,t-a\rangle=0$
have linearly independent gradients in $t$. Both maps $T_+$ and $T_-$
are smooth on all of $E$.

## Depends on

- [Tangency of an affine subspace](../spheres/tangency-to-a-sphere-at-a-point/tangency-of-an-affine-subspace.md): the contact condition on the line through $x$ and $t$.
- [Oriented triangle area](../../discrete-geometry/part-01/convex-and-general-position-of-point-sets/oriented-triangle-area.md): the sign of $\omega(t-x,a-x)$.
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): class $C^\infty$ on $E$.

## Proof depends on

- [Two tangents from an exterior point](two-tangents-from-an-exterior-point.md): the tangent lines for $x\in E$.
- [Tangent length and the power of a point](power-of-a-point/tangent-length-and-power.md): the length of each tangent segment.
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): regularity of the contact maps.

## Sources

The signed formula, transversality and smoothness are derived here. The [tangency convention](../spheres/tangency-to-a-sphere-at-a-point/tangency-of-an-affine-subspace.md) and the [sign convention for oriented area](../../discrete-geometry/part-01/convex-and-general-position-of-point-sets/oriented-triangle-area.md) specify the contact labels only (not read; unverified).
