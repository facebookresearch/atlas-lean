# Tangency point for a Buckley–Leverett flux

Let $f:[0,1]\to[0,1]$ be nondecreasing and $C^\infty$ on the closed interval, with one-sided derivatives at the endpoints. Assume

$$
f(0)=0,\qquad f(1)=1,\qquad f'(1)<1.
$$

Let $0<s_i<1$ be the inflection point: $f$ is strictly convex on $[0,s_i]$ and strictly concave on $[s_i,1]$.

There is exactly one $s^*\in(s_i,1)$ at which the tangent to the graph passes through the origin:

$$
f'(s^*)=\frac{f(s^*)}{s^*}.
$$

The function $g(s)=s f'(s)-f(s)$ is positive on $(0,s_i]$, strictly decreasing on $[s_i,1]$ and negative at $1$.

## Depends on

- [Smooth functions on the closed unit interval](../../../Analysis/real-functions/differential-calculus/smooth-functions-and-higher-derivatives/smooth-functions-on-the-closed-unit-interval/smooth-unit-interval.md)
- [Derivatives within the closed unit interval](../../../Analysis/real-functions/differential-calculus/smooth-functions-and-higher-derivatives/smooth-functions-on-the-closed-unit-interval/jet.md)
- [Convex and strictly convex functions](../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)

## Proof depends on

- [Unique root of a decreasing function](../../../Analysis/numerical-analysis/interval-arithmetic-and-certified-computation/certified-numerical-analysis/exists-unique-root-of-strict-anti-on.md)

## Sources

- R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press, 2002, for the Buckley-Leverett equation and nonconvex Riemann problems.
