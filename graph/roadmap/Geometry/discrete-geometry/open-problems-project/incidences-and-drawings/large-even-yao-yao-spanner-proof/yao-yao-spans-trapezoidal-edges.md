# The large-even Yao–Yao graph spans trapezoidal Yao edges away from grid rays

Let $k\geq42$ be an integer and $P$ a finite set of distinct planar sites that [avoid the grid rays](trapezoidal-yao-graph.md) for $2k$ sectors. Use the same fixed site priority at each apex for outgoing ties and trapezoidal first-contact ties. There is a bound $\rho_k$ depending only on $k$, with $\rho_k=\sqrt2+O(k^{-1})$ as $k\to\infty$, such that if the arc from $u$ to $v$ is in $TY_{2k}(P)$, then

$$
d_{YY_{2k}(P)}(u,v)\leq\rho_k\|u-v\|.
$$

The distance is in the underlying undirected $YY_{2k}(P)$. The comparison does not assert that the arc survives incoming-edge pruning.

## Depends on

- [Trapezoidal Yao graphs](trapezoidal-yao-graph.md), for the selected arc, the grid-ray condition and contact priorities.
- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md), with the same left-closed sectors and Euclidean shortest-path length after forgetting orientations.

## Proof depends on

- The shared angular grid identifies the initial $TY_{2k}$ choice as a first-pass Yao edge. Every ray of its ordinary sector is inside the critical arc's angular interval (the endpoints are grid rays). A site in that sector with smaller distance would contact sooner, and any tied contact is ordered by the same outgoing priority. If receiver pruning drops the arc, the retained arc from $w$ to $v$ satisfies $\|w-v\|\leq\|u-v\|$.
- [Stretch bound for the trapezoidal Yao graph away from grid rays](trapezoidal-yao-spanners.md), applied above the baseline, and [a short trapezoidal path below an empty curved trapezoid](short-path-below-empty-trapezoid.md), applied below it. In both cases the comparison path uses only edges strictly shorter than $uv$.

## Expansion

Develop the induction on trapezoidal edge lengths, including the normalized competitor geometry and the positive length budget for the retained edge in both branches. Keep the grid-ray exclusion and compatible outgoing choices when identifying the initial arc.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §4, Lemma 12 and Figure 6, pp. 62:10–62:11. This page states the special case of Lemma 12 for site sets that avoid the grid rays, with one site priority for ties; Lemma 12 is stated for every finite point set.
