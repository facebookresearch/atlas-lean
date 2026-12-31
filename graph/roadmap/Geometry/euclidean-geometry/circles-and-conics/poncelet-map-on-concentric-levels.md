# The two tangent choices on a Poncelet circle

Fix a circle $D$ of radius $r>0$ and center $a$ in the oriented Euclidean plane. Take the origin as the common center of the outer circles, not necessarily as the center of $D$. Put

$$
U=\{x\in\mathbb R^2: |x|>|a|+r\},\qquad C_R=\{x:|x|=R\}.
$$

For $x\in U$, both tangents from $x$ to $D$ meet $C_{|x|}$ again. Their two other endpoints are distinct. Write $P(x)$ for the first of these endpoints encountered counterclockwise from $x$ on $C_{|x|}$.

Then $P:U\to U$ is a smooth diffeomorphism preserving each $C_R$ for $R>|a|+r$. The second endpoint in that order is $P^{-1}(x)$.

## Depends on

- [Centre and signed radius](../spheres/spheres-with-a-centre-and-radius/centre-and-signed-radius.md): the inner circle $D$ and the outer circles $C_R$.
- [Tangency of an affine subspace](../spheres/tangency-to-a-sphere-at-a-point/tangency-of-an-affine-subspace.md): tangency of a line at a point of $D$.
- [Oriented angle of two vectors](../angles/euclidean-affine-spaces/oriented-angles/oriented-angle-of-vectors.md): the counterclockwise order starting at $x$.
- [Diffeomorphism of class C^n](../../differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md): take $n=\infty$ on the open region $U$.

## Proof depends on

- [Two tangents from an exterior point](two-tangents-from-an-exterior-point.md): the count of lines through $x$ tangent to $D$.
- [Which points of a line lie on a sphere?](line-sphere-intersection.md): the possible intersections of each tangent with $C_{|x|}$.
- [An interior point lies strictly between the ends of a secant](interior-point-of-a-secant.md): the position of each contact relative to both endpoints.
- [Smooth signed tangency branches on the exterior of a circle](smooth-signed-tangency-branches-on-the-exterior-of-a-circle.md): smoothness of the two signed contact maps on $U$.
- [Ordering the two directed tangent chords on any enclosing circle](ordering-the-two-directed-tangent-chords-on-any-enclosing-circle.md): the order of the endpoints on $C_{|x|}$ and the side of each directed chord.
- [The secant construction](../spheres/the-second-intersection-with-a-sphere/the-secant-construction.md): the second intersection as a function of the starting point and direction.
- [Composition of continuously differentiable maps on sets](../../../Analysis/calculus-in-normed-spaces/smooth-maps/composition-on-sets.md): smoothness of both endpoint maps on the full region $U$, not just on each circle.

## Expansion

- Incidence on each level: for $x\in U$, exactly two lines through $x$ are tangent to $D$. Each meets $C_{|x|}$ in exactly one further point, and the two further points are distinct.
- Reversal on each level: with $Q(x)$ the second endpoint in counterclockwise order from $x$, the inverse identities are $Q(P(x))=x$ and $P(Q(x))=x$.

## Sources

- A. Cima, A. Gasull and V. Mañosa, [*On Poncelet’s Maps*](https://arxiv.org/abs/0812.2588v1), *Computers & Mathematics with Applications* 60 (2010), 1457–1464, arXiv v1, §1, pp. 1–2 and Figure 1 (choice and inverse), §4, pp. 11–12 (the map on the exterior region and its first integral).
