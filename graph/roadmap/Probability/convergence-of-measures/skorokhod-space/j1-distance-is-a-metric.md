# The J1 distance is a metric on càdlàg paths

Let $(E,r)$ be a metric space and $T>0$. Let $D([0,T],E)$ be the set of paths $x:[0,T]\to E$ that are right-continuous on $[0,T)$ and have left limits in $E$ on $(0,T]$, let $\Lambda_T$ be the set of increasing homeomorphisms of $[0,T]$, and put

$$
d(x,y)=\inf_{\lambda\in\Lambda_T}\max\Bigl(\sup_{t\in[0,T]}|\lambda(t)-t|,\ \sup_{t\in[0,T]}r\bigl(x(t),y(\lambda(t))\bigr)\Bigr),\qquad x,y\in D([0,T],E).
$$

Then every path in $D([0,T],E)$ is bounded and has at most countably many points of discontinuity, and $d$ takes finite values and is a metric on $D([0,T],E)$.

## Expansion

A good expansion starts by checking the case of real paths on $[0,1]$ against equation (12.13) of the source below. It then states:

- a càdlàg path is bounded and has at most countably many points of discontinuity;
- symmetry, through inverse time changes, and the triangle inequality, through composed time changes;
- $d(x,y)=0$ only for $x=y$, from the right-continuity of both paths.

## Depends on

None.

## Proof depends on

None.

## Related results

- [Skorokhod space D[0,T] with J1 metric](skorokhod-space-d-0-t-with-j1-metric.md): the case $E=\mathbb R$
- [The J1 distance is symmetric](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist-comm.md) and [the triangle inequality for the J1 distance](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist-triangle.md): the same two properties for real functions on $[0,T]$

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), Section 12, Equation (12.13) and the text around it, for real paths on $[0,1]$ (not read; unverified). The form for paths in a metric space on $[0,T]$ is derived here.
