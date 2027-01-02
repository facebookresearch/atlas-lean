# Tangent and normal parallel transport along a path in Euclidean space

Let $M\subset\mathbb R^n$ be a smooth embedded submanifold without boundary, $I\subseteq\mathbb R$ an interval of positive length and $x:I\to M$ a smooth path. For $t\in I$ write $T_{x(t)}M\subseteq\mathbb R^n$ for the tangent space, translated to the origin, and $T_{x(t)}M^\perp$ for its orthogonal complement.

- A smooth map $u:I\to\mathbb R^n$ with $u(t)\in T_{x(t)}M$ for all $t$ is a **parallel tangent field** along $x$ if $\dot u(t)\in T_{x(t)}M^\perp$ for all $t$.
- A smooth map $v:I\to\mathbb R^n$ with $v(t)\in T_{x(t)}M^\perp$ for all $t$ is a **parallel normal field** along $x$ if $\dot v(t)\in T_{x(t)}M$ for all $t$.

For $s\in I$, each vector of $T_{x(s)}M$ is the value at $s$ of exactly one parallel tangent field along $x$, and each vector of $T_{x(s)}M^\perp$ is the value at $s$ of exactly one parallel normal field. Evaluating these fields at $t$ gives the **tangent** and **normal parallel transport**

$$
U_x(t,s):T_{x(s)}M\to T_{x(t)}M,\qquad U_x^\perp(t,s):T_{x(s)}M^\perp\to T_{x(t)}M^\perp .
$$

Both are linear isometries, they are the identity for $t=s$, and $U_x(t,r)\,U_x(r,s)=U_x(t,s)$ and $U_x^\perp(t,r)\,U_x^\perp(r,s)=U_x^\perp(t,s)$ for $r,s,t\in I$. For surfaces in $\mathbb R^3$ the tangent transport is [parallel transport along a smooth surface curve](../turning-and-parallel-transport/parallel-transport.md).

## Depends on

- [Smooth embedding](../../../differentiable-manifolds/differential-topology/smooth-embeddings/smooth-embedding.md)
- [Tangent space at a point](../../../differentiable-manifolds/smooth-structures/smooth-manifold/tangent-space-at-a-point.md)

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)

## Expansion

Compare the two definitions with the cited section. The linear equations $\dot u=\dot P u$ and $\dot v=-\dot P v$, where $P(t)$ is the orthogonal projection onto $T_{x(t)}M$, are the form in which a formal proof can use the listed theorem.

## Sources

- Joel W. Robbin and Dietmar A. Salamon, *Introduction to Differential Geometry*, version of 12 January 2011, §3.1, Theorems 3.3–3.4 and the construction for the normal bundle, pp. 133–141 (not read; unverified), for the definitions of the two transports.
- Existence, uniqueness and the listed properties of the two transports are derived here.
