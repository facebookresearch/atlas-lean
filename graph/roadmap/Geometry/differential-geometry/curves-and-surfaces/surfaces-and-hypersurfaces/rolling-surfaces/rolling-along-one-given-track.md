# One track and an initial alignment determine a motion without slip, twist or wobble

Let $M,S\subset\mathbb R^n$ be smooth embedded submanifolds without boundary and of the same dimension. Let $J\subseteq\mathbb R$ be an open interval, $y:J\to S$ a smooth path, $a\in J$, $p\in M$, and let $A_0\in O(n)$ satisfy $A_0T_pM=T_{y(a)}S$.

For an open interval $I$ with $a\in I\subseteq J$, call $(x,A)$ a **roll on $I$** if $x:I\to M$ is a smooth path with $x(a)=p$ and $A:I\to O(n)$ is a [contact motion](contact-motion.md) along $x$ and $y|_I$ with $A(a)=A_0$ that neither slips, twists nor wobbles.

1. There is a roll on some open interval containing $a$.
2. If $(x_1,A_1)$ is a roll on $I_1$ and $(x_2,A_2)$ is a roll on $I_2$, then $x_1=x_2$ and $A_1=A_2$ on $I_1\cap I_2$.
3. If $M$ is complete for the distance given by its induced Riemannian metric, then there is a roll on all of $J$.

If $M$ is not connected, completeness is meant for each connected component.

## Depends on

- [Contact motion of one embedded submanifold on another](contact-motion.md)

## Proof depends on

- [Tangent and normal parallel transport along a path in Euclidean space](tangent-and-normal-parallel-transport.md)
- [Developments are the tangent parts of motions without slip, twist or wobble](developments-lift-to-rolling-motions.md)
- [Is MIntegral Curve On maximal MIntegral Curve](../../../differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/is-mintegral-curve-on-maximal-mintegral.md)
- [Escape lemma, forward in time](../../../differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-ge-maximal-mintegral-curve-not-me.md)
- [Escape lemma, backward in time](../../../differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-le-maximal-mintegral-curve-not-me.md)

## Expansion

Compare the statement with the cited theorem, whose given track lies on the target surface, and with its corollary for complete surfaces. A formal proof also needs the manifold of orthonormal tangent frames of $M$, which has no page here.

## Sources

- Joel W. Robbin and Dietmar A. Salamon, *Introduction to Differential Geometry*, version of 12 January 2011, §3.3.4, Theorem 3.38 and Corollary 3.41, pp. 160–161 (not read; unverified), for the question and the construction by moving frames.
- The three assertions are derived here.
