# The real-valued $J_1$ distance on $D[0,T]$

Let $T>0$. The space $D[0,T]$ consists of the real functions on $[0,T]$ that are right-continuous on $[0,T)$ and have a finite left limit at every $0<t\le T$. The value at $T$ need not equal its left limit.

For $f,g\in D[0,T]$, their $J_1$ distance is the following nonnegative real number, where $\Lambda_T$ is the group of increasing homeomorphisms of $[0,T]$ onto itself:

$$
d(f,g)=\inf_{\lambda\in\Lambda_T}\max\!\left\{
  \sup_{0\le t\le T}|\lambda(t)-t|,\;
  \sup_{0\le t\le T}|f(t)-g(\lambda(t))|
\right\}.
$$

Thus $d$ is the real-valued restriction of the extended $J_1$ distance to pairs of càdlàg paths.

## Depends on

- [The space of real càdlàg paths](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md)
- [Time changes on a compact interval](time-changes-on-a-compact-interval.md)
- [The extended $J_1$ distance between real paths](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist.md)
- [Finiteness of the $J_1$ distance on real càdlàg paths](finite-j1-distance.md)

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), §12, “The Definition” and “The Skorohod Topology” (on the unit interval).
