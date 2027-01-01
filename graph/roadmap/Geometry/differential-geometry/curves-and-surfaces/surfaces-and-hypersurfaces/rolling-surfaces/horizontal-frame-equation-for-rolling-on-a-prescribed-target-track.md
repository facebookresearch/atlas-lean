# Horizontal frame equation for rolling on a prescribed target track

Let $M,S\subseteq\mathbb R^n$ be smooth embedded submanifolds without boundary
of the same dimension $m$. Fix a smooth target path $y:J\to S$ on an open
interval $J\subseteq\mathbb R$, a time $a\in J$, a point $p\in M$ and an
orthogonal map $A_0\in O(n)$ with $A_0T_pM=T_{y(a)}S$.

For an open interval $I$ with $a\in I\subseteq J$, a **roll on $I$** consists
of a smooth source path $x:I\to M$ and a [contact motion](contact-motion.md)
$A:I\to O(n)$ along $x$ and $y|_I$ without slip, twist or wobble, with
$x(a)=p$ and $A(a)=A_0$.

There is a roll on some such interval. Any two rolls with these initial
data agree in both $x$ and $A$ on the entire intersection of their intervals.

Choose a parallel orthonormal tangent frame $Y$ along $y$, viewed at each
$t$ as a linear isometry $Y(t):\mathbb R^m\to T_{y(t)}S$ onto the tangent
space. Set $v(t)=Y(t)^{-1}\dot y(t)$. For any roll the source frame
$X(t)=A(t)^{-1}Y(t)$ is an orthonormal tangent frame along $x$ satisfying

$$
\dot x(t)=X(t)v(t),\qquad
\dot X_i(t)\perp T_{x(t)}M\quad(1\le i\le m),\qquad
X(a)=A_0^{-1}Y(a),
$$

where $X_i$ are its columns and the derivatives are taken in $\mathbb R^n$.
Conversely, each smooth solution $(x,X)$ of this system with $x(a)=p$ and
$X$ an orthonormal tangent frame along $x$ determines exactly one such roll
with $A(t)X(t)=Y(t)$.

The target velocity may vanish and $A_0$ may reverse orientation. When
$m=0$ the tangent frame is empty and the tracks are constant. When $m=n$
the normal frame is empty.

## Depends on

- [Contact motion of one embedded submanifold on another](contact-motion.md)
- [Tangent and normal parallel transport along a path in Euclidean space](tangent-and-normal-parallel-transport.md)

## Proof depends on

- [Local frames with prescribed values](../../../differentiable-manifolds/vector-bundles/smooth-sections-and-local-frames/exists-is-local-frame-on-apply-eq.md)
- [Local existence of integral curves](../../../differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/integral-curve-of-a-vector-field/local-existence-of-integral-curves.md)
- [The maximal integral curve solves the vector field equation](../../../differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/is-mintegral-curve-on-maximal-mintegral.md)
- [Agreement with the maximal integral curve](../../../differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/integral-curve-of-a-vector-field/eq-on-maximal-mintegral-curve.md)
- [Developments are the tangent parts of motions without slip, twist or wobble](developments-lift-to-rolling-motions.md)

## Expansion

Separate the horizontal equation on the bundle of tangent frames, with time
as a coordinate, from the reconstruction of the normal part of the motion.

## Sources

- The frame equation and local rolling result are derived here.
- Joel W. Robbin and Dietmar A. Salamon, *Introduction to Differential Geometry*, version of 12 January 2011, §3.3.4, Theorem 3.38 and Corollary 3.41, pp. 160–161 (not read; unverified), for the question and the construction by moving frames.
