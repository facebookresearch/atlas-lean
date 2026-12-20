# A metric space excluding large satellite configurations

A metric space has the Besicovitch covering property if there exist a natural number $N$ and a real $\tau>1$ for which the following satellite configuration is impossible. It would consist of $N+1$ centers $c_i$ with positive radii $r_i$. Each distinct pair admits an ordering $(i,j)$ with $r_i\le d(c_i,c_j)$ and $r_j\le\tau r_i$, where $d$ is the metric. For every $i<N$ this ordering must work with $j=N$, and in addition $d(c_i,c_N)\le r_i+r_N$. No measure is part of the definition. An empty space satisfies it since it has no possible centers; on a nonempty space $N=0$ cannot witness it because a single positive-radius ball is a configuration.

Source: Mathlib, [`HasBesicovitchCovering`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/Besicovitch.lean#L155 "HasBesicovitchCovering").
