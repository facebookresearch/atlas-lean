# Stationary energy characterizes affine geodesics

Let $S\subset\mathbb R^3$ be a smooth embedded surface without boundary, let $a<b$, and let $c:[a,b]\to S$ be smooth. Say that $c$ is stationary for energy if, for every $\epsilon>0$ and smooth family $(s,t)\mapsto c_s(t)$ on $(-\epsilon,\epsilon)\times[a,b]$ with values in $S$, $c_0=c$, $c_s(a)=c(a)$, and $c_s(b)=c(b)$, the derivative at $s=0$ of $\tfrac12\int_a^b |c_s'(t)|^2\,dt$ is zero. Then $c$ is stationary for energy if and only if it is an affine geodesic: $c''(t)$ is orthogonal to $T_{c(t)}S$ at every $t\in[a,b]$. Here the norm and orthogonality are Euclidean, and zero speed is allowed, so a constant path satisfies the criterion when the endpoints agree.

## Depends on

- [Testing acceleration in the tangent plane](tangent-acceleration.md)
- [Tangent vectors of a surface](../smooth-embedded-surface-patches/tangent-vectors.md)

## Proof depends on

- [First variation of fixed-endpoint energy](fixed-endpoint-energy-variation.md)
- [Realizing a chart-supported tangent field by a variation](chart-local-fixed-endpoint-variation.md)

## Sources

- J. W. Robbin and D. A. Salamon, Introduction to Differential Geometry, ETH Zürich lecture notes, 12 January 2011 version, Remark 2.14, p. 90; Theorem 2.17, equivalence of (i) and (iii), pp. 92–93.
