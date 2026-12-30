# Zero J1 distance and equality of paths

Let $(E,r)$ be a metric space and $T > 0$. For all càdlàg paths $x,y:[0,T]\to E$,

$$
d(x,y)=0\quad\Longleftrightarrow\quad x(t)=y(t)\ \text{for all }t\in[0,T],
$$

where $d$ is the J1 distance.

## Depends on

- [The J1 distance for metric-valued paths](j1-distance-for-metric-valued-paths.md)

## Proof depends on

- [Triangle inequality for pseudometric distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md)

## Expansion

It remains to check that for $0\le t < T$ the two paths can be compared at times
approaching $t$ from the right even if the time changes move $t$ to its left.
Check right-continuity of both paths in this argument, the fixed endpoint $T$,
and the identity time change for the converse.

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), Section 12, Equation (12.13) and the text around it, for real paths on $[0,1]$ (not read; unverified). The form for paths in a metric space on $[0,T]$ is derived here.
