# The J1 distance for metric-valued paths

Let $(E,r)$ be a metric space and let $T > 0$ be real. Write $D([0,T],E)$ for the paths
$x:[0,T]\to E$ that are right-continuous on $[0,T)$ and have left limits in $E$ on $(0,T]$.
Let $\Lambda_T$ consist of the strictly increasing homeomorphisms of $[0,T]$ onto itself.

For $x,y\in D([0,T],E)$ the J1 distance is

$$
d(x,y)=\inf_{\lambda\in\Lambda_T} C_\lambda(x,y),
\qquad
C_\lambda(x,y)=\max\left\{
\sup_{0\le t\le T}|\lambda(t)-t|,\;
\sup_{0\le t\le T}r\bigl(x(t),y(\lambda(t))\bigr)
\right\}.
$$

Here $C_\lambda$ is the cost of a time change. Take the suprema and infimum in
$[0,+\infty]$, identifying finite values with nonnegative real numbers.

## Depends on

- [Separation by a finite real distance](../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

None.

## Expansion

It remains to check the formula for real paths on $[0,1]$ against equation (12.13) and
the surrounding text in Section 12. In particular, check which path carries the time
change and which norm measures its displacement. Check the extension to a general
metric space and $T > 0$ separately.

## Related results

- [Skorokhod space D[0,T] with J1 metric](skorokhod-space-d-0-t-with-j1-metric.md) for the case $E=\mathbb R$.

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), Section 12, Equation (12.13) and the text around it, for real paths on $[0,1]$ (not read; unverified). The form for paths in a metric space on $[0,T]$ is derived here.
