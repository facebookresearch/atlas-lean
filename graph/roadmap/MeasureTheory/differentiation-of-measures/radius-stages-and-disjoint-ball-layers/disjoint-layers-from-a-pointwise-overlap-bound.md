# Disjoint layers from a pointwise overlap bound

Let $A\subset\mathbb R^n$ be the bounded set of centers in the radius-stage construction, with $n\ge1$. List the selected closed balls in nonincreasing order of radius; only finitely many have radius above any given positive threshold. Suppose their pointwise multiplicity is at most the integer $P\ge1$. Form a first layer by taking each ball in turn if it is disjoint from the balls already in that layer. If the centers are not yet covered, repeat with the remaining balls.

At most $4^nP+1$ such layers suffice to cover $A$. The selected **closed balls** are disjoint within each layer, including their boundaries; balls in different layers need not be disjoint. The sets to be covered are the original centers, not the union of all input balls.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof sketch

Suppose a center is still uncovered after $m$ layers. Take a stage-selected ball $C(x,r)$ containing it. The ball was omitted by each of these layers, so in each layer choose one earlier ball $C(y,R)$ meeting it. The chosen balls are distinct, $R\ge r$, and $|y-x|\le R+r$. Each contains an open subball of radius $r/2$ inside $B(x,2r)$. Indeed, if $|y-x|\le R-r/2$, center the subball at $x$. Otherwise move from $x$ toward $y$ by $|y-x|-R+r/2$, at most $3r/2$. Both containments hold even if the original closed balls are tangent.

At each point the number of these subballs is at most $P$, since each belongs to a distinct selected ball. Integrating their indicators gives $m|B(0,r/2)|\le P|B(0,2r)|$, or $m\le4^nP$. A center still uncovered after $4^nP+1$ layers would contradict this bound.

## Proof depends on

- [Greedy radius stages and their overlap](greedy-radius-stages-and-their-overlap.md): the constructed family has bounded multiplicity and only finitely many balls above each positive threshold, so it can be put in the required radius order.
- [Integral of a constant on a set](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): integrating a unit indicator gives the volume of its subball.
- [Additivity of the integral when one function is measurable](../../integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md): sum the indicator integrals, using finite additivity of the integral.
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): the ratio of the volumes at radii $2r$ and $r/2$ is $4^n$.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§4.1, proof of Theorem 4.2(2), ordering and greedy disjoint subfamilies, pp. 92–93](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=95); [half-radius subballs and the bound on the number of obstructing layers, p. 93](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=96).
