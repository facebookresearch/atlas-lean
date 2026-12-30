# J1 time changes have finite cost

Let $(E,r)$ be a metric space and $T > 0$. For any two càdlàg paths $x,y:[0,T]\to E$
and every increasing homeomorphism $\lambda$ of $[0,T]$ onto itself, the J1 distance
and time-change cost satisfy

$$
0\le d(x,y)\le C_\lambda(x,y) < \infty.
$$

## Depends on

- [The J1 distance for metric-valued paths](j1-distance-for-metric-valued-paths.md)

## Proof depends on

- [Càdlàg functions are bounded on compact sets](cadlag-compact-image-is-bounded.md)
- [Triangle inequality for pseudometric distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md)

## Expansion

It remains to check that the compact-interval boundedness theorem applies to each
path, that the two bounds control the distance between values of different paths,
and that the family of time changes is nonempty.

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), Section 12, Equation (12.13) and the text around it, for real paths on $[0,1]$ (not read; unverified). The form for paths in a metric space on $[0,T]$ is derived here.
