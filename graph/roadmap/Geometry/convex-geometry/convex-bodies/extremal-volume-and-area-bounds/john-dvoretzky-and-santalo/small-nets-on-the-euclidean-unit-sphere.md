# Small nets on the Euclidean unit sphere

For every integer $k\ge 1$ and $0<\delta<1$, there is a finite set $N\subseteq S^{k-1}=\{x\in\mathbb R^k:|x|=1\}$ such that

$$
\#N\le (4/\delta)^k,\qquad
\forall\theta\in S^{k-1}\ \exists\psi\in N:\ |\theta-\psi|\le\delta.
$$

Here $|\cdot|$ is the Euclidean norm. The centers are on the sphere, and distances are chord lengths.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)

## Proof depends on

- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md): around finitely many points at pairwise distances greater than $\delta$, the open balls of radius $\delta/2$ are disjoint.
- [Euclidean Volume](../../symmetric-mahler-volume-bound/euclidean-volume.md): use the same Euclidean volume for every ball.
- [Finite additivity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md): sum the volumes of the disjoint balls.
- [Monotonicity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md): compare the union with the ball of radius $1+\delta/2$ about zero.

## Sources

- Keith Ball, [*An Elementary Introduction to Modern Convex Geometry*](https://library.slmath.org/books/Book31/files/ball.pdf), in *Flavors of Geometry*, MSRI Publications 31 (1997), Lecture 9, pp. 48–49, the net bound immediately before Lemma 9.2. See Lecture 2, pp. 11–12, for the packing argument with spherical caps.
- For the ambient ball comparison, Mathlib, [`MeasureTheory.Measure.addHaar_ball_of_pos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L445-L447). For the passage from packing to covering, [`Metric.coveringNumber_le_packingNumber`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/CoveringNumbers.lean#L350-L355).
