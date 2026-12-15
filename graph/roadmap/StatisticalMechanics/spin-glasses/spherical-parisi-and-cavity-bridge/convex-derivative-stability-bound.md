# Convex derivative stability under pointwise errors

If two differentiable convex functions are close at a point and its two neighbors, then their derivatives at the point differ by at most a local slope increment plus the scaled pointwise errors.

Let $\theta$ and $\psi$ be differentiable convex real functions on an interval containing $[x-y,x+y]$, where $y>0$. Define

$$
U_y(x):=\frac{|\psi(x+y)-\theta(x+y)|+|\psi(x-y)-\theta(x-y)|+|\psi(x)-\theta(x)|}{y}.
$$

**Lemma (Panchenko, 2007, Lemma 2).** One has

$$
|\theta'(x)-\psi'(x)|
\le \psi'(x+y)-\psi'(x-y)+U_y(x).
$$

## Depends on

None.

## Proof depends on

None.

## Proof

Convexity traps each derivative between its backward and forward secant slopes. Comparing the two pairs of secant slopes and accounting for the three pointwise differences gives the stated upper and lower bounds.

## Sources

- D. Panchenko, "A note on Talagrand's positivity principle", *Electronic Communications in Probability* 12 (2007), 401–410, Lemma 2 and equation (8), [doi:10.1214/ECP.v12-1326](https://doi.org/10.1214/ECP.v12-1326).
