# J1 convergence to a continuous path is uniform convergence

Let $(E,r)$ be a metric space and $T>0$. Let $D([0,T],E)$ be the set of paths $x:[0,T]\to E$ that are right-continuous on $[0,T)$ and have left limits in $E$ on $(0,T]$, let $\Lambda_T$ be the set of increasing homeomorphisms of $[0,T]$, and put

$$
d(x,y)=\inf_{\lambda\in\Lambda_T}\max\Bigl(\sup_{t\in[0,T]}|\lambda(t)-t|,\ \sup_{t\in[0,T]}r\bigl(x(t),y(\lambda(t))\bigr)\Bigr),\qquad x,y\in D([0,T],E).
$$

1. For all $x,y\in D([0,T],E)$, $d(x,y)\le\sup_{t\in[0,T]}r(x(t),y(t))$.
2. If $x$ is continuous, with modulus of continuity $w_x(\delta)=\sup\{r(x(s),x(t)):|s-t|\le\delta\}$, then for every $y\in D([0,T],E)$ and every $\delta>d(x,y)$,

    $$
    \sup_{t\in[0,T]}r(x(t),y(t))\le w_x(\delta)+\delta .
    $$

Hence, for continuous $x$ and $x_n\in D([0,T],E)$, $d(x_n,x)\to0$ if and only if $x_n\to x$ uniformly on $[0,T]$. In particular $d$ and the uniform metric induce the same topology on the set $C([0,T],E)$ of continuous paths.

## Expansion

A good expansion starts by checking the case of real paths on $[0,1]$ against the comparison of Skorohod and uniform convergence in Section 12 of the source below, and by finding its page. It then states the two inequalities separately, and deduces the equivalence from the uniform continuity of a continuous path on $[0,T]$.

## Depends on

- [The J1 distance for metric-valued paths](j1-distance-for-metric-valued-paths.md)

## Proof depends on

- [The J1 metric on càdlàg paths in a metric space](j1-metric-on-cadlag-paths.md)
- [Càdlàg functions are bounded on compact sets](cadlag-compact-image-is-bounded.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)

## Related results

- [The J1 distance is bounded by the uniform distance](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist-le-i-sup-edist.md) and [continuous paths embed continuously in the Skorokhod space](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/continuous-of-continuous.md): item 1 and one direction of the equivalence, for real paths

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), Section 12, the comparison of Skorohod and uniform convergence, for real paths on $[0,1]$ (not read; unverified). The form for paths in a metric space on $[0,T]$ is derived here.
