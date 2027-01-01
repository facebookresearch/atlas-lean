# Continuation of a roll on a componentwise complete source

Let $M,S\subseteq\mathbb R^n$ be smooth embedded submanifolds without boundary
of the same dimension. Suppose every connected component of $M$ is complete
for its induced Riemannian distance, the infimum of the lengths of paths
of class $C^1$ in that component joining the two points. The source need
not be connected and the target $S$ need not be complete.

Let $J\subseteq\mathbb R$ be an open interval and $y:J\to S$ a smooth
prescribed target path. Fix $a\in J$, $p\in M$ and $A_0\in O(n)$ with
$A_0T_pM=T_{y(a)}S$.

There is exactly one pair consisting of a smooth source path $x:J\to M$
and a [contact motion](contact-motion.md) $A:J\to O(n)$ along $x$ and $y$
such that $x(a)=p$, $A(a)=A_0$ and the motion neither slips, twists nor
wobbles. Every roll with these data on
an open subinterval containing $a$ is the restriction of this pair.

The interval $J$ may be unbounded. No limit at an endpoint of $J$ is
required. For a constant target path the roll is $x(t)=p$, $A(t)=A_0$
throughout $J$.

## Depends on

- [Contact motion of one embedded submanifold on another](contact-motion.md)
- [Riemannian extended distance](../../../differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/riemannian-extended-distance.md) restricted to a connected component
- [Completeness](../../../../../Topology/uniform-spaces/complete-space.md) for that distance

## Proof depends on

- [Horizontal frame equation for rolling on a prescribed target track](horizontal-frame-equation-for-rolling-on-a-prescribed-target-track.md)
- [Length of a path in a manifold](../../../differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/length-of-a-path-in-a-manifold.md)
- [Extended metric space defined by a Riemannian metric](../../../differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/extended-metric-from-a-riemannian-metric.md)
- [The orthogonal group is compact](../../../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/is-compact-orthogonal-group.md)
- [Escape lemma, forward in time](../../../differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-ge-maximal-mintegral-curve-not-me.md)
- [Escape lemma, backward in time](../../../differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-le-maximal-mintegral-curve-not-me.md)

## Expansion

At each finite endpoint of a maximal roll inside $J$, distinguish convergence
of the source path in its component from compactness of the orthonormal
frames over a compact chart neighborhood of the limit.

## Sources

- The continuation result is derived here.
- Joel W. Robbin and Dietmar A. Salamon, *Introduction to Differential Geometry*, version of 12 January 2011, §3.3.4, Theorem 3.38 and Corollary 3.41, pp. 160–161 (not read; unverified), for the question and the construction by moving frames.
