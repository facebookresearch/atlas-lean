# Satellite configurations in a metric space

For a metric space $X$, a natural number $N$ and a real parameter $\tau$, a satellite configuration consists of centers $c_0,\ldots,c_N$ in $X$ and positive real radii $r_0,\ldots,r_N$. For each distinct pair of indices $i,j$, in at least one of the two orders one has

$$
r_i\le d(c_i,c_j),\qquad r_j\le\tau r_i.
$$

For every $i<N$, the order $i,N$ must work and one also requires $d(c_i,c_N)\le r_i+r_N$. The definition uses this distance bound, not a requirement that balls intersect.

## Sources

- Mathlib, [`Besicovitch.SatelliteConfig`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/Besicovitch.lean#L124-L133).
