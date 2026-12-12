# Stretch bound for the trapezoidal Yao graph away from grid rays

Let $k>24$ be an integer and $P$ a finite set of distinct planar sites that [avoid the grid rays](trapezoidal-yao-graph.md) for $k$ sectors. Resolve outgoing distance ties and trapezoidal contact ties by the same fixed site priority at each apex. Then the undirected graph underlying $TY_k(P)$ is a geometric $\tau_k$-spanner, where

$$
\tau_k=\bigl(1-2\sin(\pi/k+\pi/8)\bigr)^{-1}.
$$

## Depends on

- [Trapezoidal Yao graphs](trapezoidal-yao-graph.md), including the grid-ray condition and the critical-arc rule.
- [Geometric spanner](../../../../../ComputerScience/computational-geometry-and-graphics/proximity-and-geometric-algorithms/well-separated-pair-decompositions/geometric-spanner.md).

## Proof depends on

- [Stretch bound for the overlapping Yao graph](overlapping-yao-spanners.md). The comparison in Lemma 10 uses a shape on the starting ray of an overlapping sector and a reflected shape on its ending ray. Both rays belong to the grid. The critical-arc directions cover that sector because $2\theta\geq\gamma\geq\pi/2$.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §3, Lemma 10 and Figure 4, pp. 62:7–62:8. This page states the special case of Lemma 10 for site sets that avoid the grid rays, with one site priority for ties; Lemma 10 is stated for every finite point set.
