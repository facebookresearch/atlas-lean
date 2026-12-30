# Contact motion of one embedded submanifold on another

Let $M,S\subset\mathbb R^n$ be smooth embedded submanifolds without boundary and of the same dimension $m$ (surfaces for $m=2$), and let $x:I\to M$ and $y:I\to S$ be smooth paths on an interval $I$ of positive length. A **contact motion** along the tracks $x$ and $y$ is a smooth map $A:I\to O(n)$ with

$$
A(t)\,T_{x(t)}M=T_{y(t)}S\qquad\text{for every }t\in I .
$$

It moves $M$ by the isometries $z\mapsto y(t)+A(t)(z-x(t))$, which carry the point $x(t)$ to $y(t)$. Such a motion

- **does not slip** if $A(t)\dot x(t)=\dot y(t)$ for every $t$;
- **does not twist** if $\dot A(t)$ maps $T_{x(t)}M$ into $T_{y(t)}S^\perp$ for every $t$;
- **does not wobble** if $\dot A(t)$ maps $T_{x(t)}M^\perp$ into $T_{y(t)}S$ for every $t$.

The last condition is empty when $m=n$, and the second one is empty when $m=0$. This is contact of first order: the submanifolds may cross each other at the point of contact.

## Depends on

- [Smooth embedding](../../../differentiable-manifolds/differential-topology/smooth-embeddings/smooth-embedding.md)
- [Tangent space at a point](../../../differentiable-manifolds/smooth-structures/smooth-manifold/tangent-space-at-a-point.md)

## Expansion

Compare the definition and the three conditions with the cited passages, in particular whether the source requires the motion to be smooth or only differentiable.

## Sources

- Joel W. Robbin and Dietmar A. Salamon, *Introduction to Differential Geometry*, version of 12 January 2011, §3.3.1, Definition 3.18, p. 151, §3.3.2, Definition 3.24, p. 153, and §3.3.3, Lemmas 3.29–3.30, pp. 156–157 (not read; unverified), for the motion and the three conditions.
