# The two tangent choices on a Poncelet circle

Fix a circle $D$ of radius $r>0$ and center $a$ in the oriented Euclidean plane. Take the origin as the common center of the outer circles, not necessarily as the center of $D$. Put

$$
U=\{x\in\mathbb R^2: |x|>|a|+r\},\qquad C_R=\{x:|x|=R\}.
$$

For $x\in U$, both tangents from $x$ to $D$ meet $C_{|x|}$ again. Their two other endpoints are distinct. Write $P(x)$ for the first of these endpoints encountered counterclockwise from $x$ on $C_{|x|}$.

Then $P:U\to U$ is a smooth diffeomorphism preserving each $C_R$ for $R>|a|+r$. The second endpoint in that order is $P^{-1}(x)$.

## Depends on

- [Diffeomorphism of class C^n](../../differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md): take $n=\infty$ on the open region $U$.

## Proof depends on

- [Tangent length and the power of a point](power-of-a-point/tangent-length-and-power.md): identify the distance from the starting point to either point of contact.
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): continue each transverse choice of contact point locally.

## Expansion

- Solve for the two points of contact on $D$ using perpendicularity to the radii. Check transversality using $|x-a|>r$, and put each contact strictly inside the outer disk before taking the second intersection.
- Show that the first endpoint gives the directed chord with $D$ on its left. Reverse the chord to obtain the opposite choice at the other end. Prove smoothness of both branches as the point and the radius vary, using the strict order of the endpoints to keep the local choices consistent.

## Sources

- A. Cima, A. Gasull and V. Mañosa, [*On Poncelet’s Maps*](https://arxiv.org/abs/0812.2588v1), *Computers & Mathematics with Applications* 60 (2010), 1457–1464, arXiv v1, §1, pp. 1–2 and Figure 1 (choice and inverse), §4, pp. 11–12 (the map on the exterior region and its first integral).
