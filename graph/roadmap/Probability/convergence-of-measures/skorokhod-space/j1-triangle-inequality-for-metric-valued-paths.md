# Triangle inequality for the J1 distance on metric-valued paths

Let $(E,r)$ be a metric space and $T > 0$. For all càdlàg paths $x,y,z:[0,T]\to E$,
the J1 distance satisfies

$$
d(x,z)\le d(x,y)+d(y,z).
$$

## Depends on

- [The J1 distance for metric-valued paths](j1-distance-for-metric-valued-paths.md)

## Proof depends on

- [J1 time changes have finite cost](finite-cost-of-j1-time-changes.md)
- [Triangle inequality for pseudometric distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md)

## Expansion

It remains to check the time displacement and path discrepancy for a composition
of two time changes. Check the passage to the two infima without assuming either
infimum is attained.

## Related results

- [Triangle inequality for the J1 distance](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist-triangle.md) for real functions on $[0,T]$.

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), Section 12, Equation (12.13) and the text around it, for real paths on $[0,1]$ (not read; unverified). The form for paths in a metric space on $[0,T]$ is derived here.
