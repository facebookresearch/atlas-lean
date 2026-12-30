# Smooth choices of contact for every enclosing circle

Fix a circle $D$ of center $a$ and radius $r>0$ in an oriented Euclidean
plane. Let $E=\{x:|x-a|>r\}$ and write $\omega$ for the oriented area
form, positive on a positively oriented basis.

For each $x\in E$ and each sign $\varepsilon\in\{+1,-1\}$ there is a
unique point $t=T_\varepsilon(x)$ satisfying

$$
|t-a|=r,\qquad \langle x-t,t-a\rangle=0,\qquad
\varepsilon\,\omega(t-x,a-x)>0.
$$

The two contact maps $T_+$ and $T_-$ are smooth as plane-valued functions
on $E$. Their labels give the same order for **every** circle $C$ through
$x$ with center $o$ and radius $R$ satisfying $|a-o|+r<R$. Starting at
$x$ and going counterclockwise around $C$, one meets the other endpoint
of the tangent through $T_+(x)$ first and that through $T_-(x)$ second.
Thus the first directed chord has $a$ strictly on its left.

## Depends on

- [Tangency of an affine subspace](../spheres/tangency-to-a-sphere-at-a-point/tangency-of-an-affine-subspace.md): the contact condition on the line through $x$ and $t$.
- [Oriented triangle area](../../discrete-geometry/part-01/convex-and-general-position-of-point-sets/oriented-triangle-area.md): the sign of $\omega(t-x,a-x)$.
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): class $C^\infty$ on $E$.
- [The secant construction](../spheres/the-second-intersection-with-a-sphere/the-secant-construction.md): the endpoints on $C$ in the directions $T_+(x)-x$ and $T_-(x)-x$.
- [Oriented angle of two vectors](../angles/euclidean-affine-spaces/oriented-angles/oriented-angle-of-vectors.md): counterclockwise order from $x$ about $o$.

## Proof depends on

- [Two tangents from an exterior point](two-tangents-from-an-exterior-point.md): the tangent lines for $x\in E$.
- [Tangent length and the power of a point](power-of-a-point/tangent-length-and-power.md): the length of each tangent segment.
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): regularity of the contact maps.
- [Which points of a line lie on a sphere?](line-sphere-intersection.md): the intersections of each contact line with $C$.
- [An interior point lies strictly between the ends of a secant](interior-point-of-a-secant.md): the position of each contact on its chord.

## Expansion

- Uniqueness for each sign and transversality of the contact equations $|t-a|^2=r^2$ and $\langle x-t,t-a\rangle=0$ in $t$.
- Smoothness on the entire exterior $E$.
- Strict inclusion of both contacts in the open disk bounded by $C$ and agreement of the signs with the endpoint order for every such $C$.

## Sources

The smooth labeling on $E$ and its agreement with the order for every enclosing circle are derived here. The [tangency convention](../spheres/tangency-to-a-sphere-at-a-point/tangency-of-an-affine-subspace.md) and the [sign convention for oriented area](../../discrete-geometry/part-01/convex-and-general-position-of-point-sets/oriented-triangle-area.md) specify the contact labels only.
