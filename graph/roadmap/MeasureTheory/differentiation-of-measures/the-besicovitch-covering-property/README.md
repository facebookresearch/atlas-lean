# The Besicovitch covering property

A metric space has the Besicovitch covering property if there exist a natural number $N$ and a real $\tau>1$ for which the following satellite configuration is impossible. It would consist of $N+1$ centers $c_i$ with positive radii $r_i$. Each distinct pair admits an ordering $(i,j)$ with $r_i\le d(c_i,c_j)$ and $r_j\le\tau r_i$, where $d$ is the metric. For every $i<N$ this ordering must work with $j=N$, and in addition $d(c_i,c_N)\le r_i+r_N$. No measure is part of the definition. An empty space satisfies it since it has no possible centers; on a nonempty space $N=0$ cannot witness it because a single positive-radius ball is a configuration.

## Idea

The distinguished last center is near the other balls, but each earlier open ball misses that center. Excluding large configurations of this kind bounds how many disjoint layers are needed in a covering argument. The distance bound is the condition used in a general metric space; it does not require two closed balls actually to meet.

## Statements

- [A metric space excluding large satellite configurations](a-metric-space-excluding-large-satellite-configu.md)

## In Mathlib

- [`Besicovitch.isEmpty_satelliteConfig_multiplicity`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/BesicovitchVectorSpace.lean#L489 "Besicovitch.isEmpty_satelliteConfig_multiplicity") proves the satellite exclusion for a finite-dimensional real normed space with a space-specific multiplicity and scale parameter.
- [`Besicovitch.exists_disjoint_closedBall_covering_ae`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/Besicovitch.lean#L833 "Besicovitch.exists_disjoint_closedBall_covering_ae") uses the property in a second-countable metric space with measurable opens and an s-finite measure: given arbitrarily small admissible positive radii at each point of any set and positive individual upper bounds, countably many disjoint admissible closed balls of radii strictly below those bounds cover the set up to null mass.
