# Finite open interval subcover with overlap at most two

Let $\mathcal{I}$ be a finite set of bounded open intervals $(a, b) \subset \mathbb{R}$ with
$a < b$, and let $S \subseteq \mathbb{R}$ be contained in $\bigcup_{I \in \mathcal{I}} I$. Then
there exists a subset $\mathcal{J} \subseteq \mathcal{I}$ such that
$S \subseteq \bigcup_{I \in \mathcal{J}} I$ and no point $x \in \mathbb{R}$ belongs to more than
two intervals of $\mathcal{J}$.

The intervals of $\mathcal{J}$ are intervals of $\mathcal{I}$, unchanged: none is enlarged or
shrunk. Intervals may share an endpoint, and no measure enters. If $S = \emptyset$, one may take
$\mathcal{J} = \emptyset$.

## Depends on

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md):
  a bounded open interval $(a, b)$ with $a < b$ is the open ball of radius $(b - a)/2$ about
  $(a + b)/2$.

## Proof depends on

- [Three overlapping open intervals have one covered by the other two](three-overlapping-open-intervals-covered-by-two.md):
  any point in three distinct intervals of a minimum-cardinality subcover gives a redundant
  interval whose removal preserves the cover.

## Sources

- The selection statement and its proof are derived here. It supplies the covering step for
  uncentered maximal inequalities for Radon measures on the line; background estimates appear in
  Juha Kinnunen, *Real Analysis* (Aalto University, 2026),
  [§4.5, Remark 4.37, p. 111](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=114)
  (not read; unverified).
