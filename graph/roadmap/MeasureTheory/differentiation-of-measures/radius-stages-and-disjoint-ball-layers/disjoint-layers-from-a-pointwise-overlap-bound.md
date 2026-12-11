# Disjoint layers from a pointwise overlap bound

Consider the finite or countable collection of selected closed Euclidean balls in the radius-stage construction, in dimension $n\ge1$. More generally, the counting argument uses only that the radii are positive, only finitely many exceed each positive threshold, and the balls have pointwise multiplicity at most an integer $P\ge1$. List them by nonincreasing radius, with any order among equal radii.

For any listed ball $C(x,r)$, at most $4^n P$ earlier balls can meet it. Thus the greedy disjoint-family construction needs at most $4^nP+1$ layers: in radius order, assign each ball to the first layer where it meets no earlier member. Here disjoint means the **closed balls** have empty intersection, not just that their interiors are disjoint. In particular the combined layers cover the original center set in the radius-stage construction.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof sketch

Take any finite list of earlier balls meeting $C(x,r)$. For each $C(y,R)$ on that list we have $R\ge r$ and $|y-x|\le R+r$. It contains an open ball of radius $r/2$ inside $B(x,2r)$. To see this, if $|y-x|\le R-r/2$, center the subball at $x$. Otherwise move from $x$ toward $y$ by $|y-x|-R+r/2$, at most $3r/2$. A subball about this point has the two required containments, including when the original closed balls are tangent.

At each point the number of these subballs is at most $P$, since each belongs to its own original ball. If there are $m$ subballs, integrate the sum of their indicators to obtain $m|B(0,r/2)|\le P|B(0,2r)|$, or $m\le4^nP$. A ball excluded from each of $m$ previously formed layers would have an earlier intersecting ball in each one. These are distinct, so $4^nP+1$ layers suffice.

## Proof depends on

- [Greedy radius stages and their overlap](greedy-radius-stages-and-their-overlap.md): the constructed family has bounded multiplicity and only finitely many balls above each positive threshold, so it can be put in the required radius order.
- [Integral of a constant on a set](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): integrating a unit indicator gives the volume of its subball.
- [Additivity of the integral when one function is measurable](../../integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md): sum the indicator integrals, using finite additivity of the integral.
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): the ratio of the volumes at radii $2r$ and $r/2$ is $4^n$.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§4.1, proof of Theorem 4.2(2), ordering and greedy disjoint subfamilies, pp. 92–93](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=95); [half-radius subballs and the bound on the number of obstructing layers, p. 93](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=96).
