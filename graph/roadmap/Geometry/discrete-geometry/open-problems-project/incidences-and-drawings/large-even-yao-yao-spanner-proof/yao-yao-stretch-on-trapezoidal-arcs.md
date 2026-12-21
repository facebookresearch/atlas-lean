# The large-even Yao–Yao graph spans trapezoidal Yao edges away from grid rays

Let $k\geq42$ be an integer and $P$ a finite set of distinct planar sites. Use the same positive horizontal polar axis at each site and $2k$ sectors of width $\pi/k$, including the starting ray but not the ending ray. Assume that no direction between distinct sites is a multiple of $\pi/k$. At each apex, use the same fixed site priority for ties in the first Yao step and in trapezoidal first contact. Incoming pruning may use its own fixed tie rule.

There is a bound $\rho_k$ depending only on $k$, with $\rho_k=\sqrt{2}+O(k^{-1})$ as $k\to\infty$, such that for every arc $u\to v$ in $TY_{2k}(P)$,

$$
d_{YY_{2k}(P)}(u,v)\leq \rho_k\|u-v\|.
$$

Here $d_{YY_{2k}(P)}$ is shortest-path length with Euclidean weights after forgetting orientations. The comparison does not assert that $u\to v$ survives pruning. It is vacuous if there are no trapezoidal arcs.

## Depends on

- [Trapezoidal Yao graphs](trapezoidal-yao-graph.md), for the selected arc, grid-ray avoidance, and contact priorities.
- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md), for the ordinary Yao sectors, the reverse step, and the undirected distance convention.

## Proof depends on

- [Curved trapezoid and its critical arc](curved-trapezoid.md), for the radial boundary and the empty normalized copy.
- [Detour bound in a sector](sector-detour-bound.md), with $v$ as the apex, for the strictly shorter pair $uw$.
- [Stretch bound for the trapezoidal Yao graph away from grid rays](trapezoidal-yao-spanners.md), for a short comparison path when the retained sender is above the baseline.
- [Bounds for a retained sender below the baseline](retained-sender-below-trapezoid.md) and [a short trapezoidal path below an empty curved trapezoid](short-path-below-empty-trapezoid.md), for the other comparison path and its edge lengths.

## Expansion

Induct on the distinct arc lengths of $TY_{2k}(P)$. Write $\delta=\pi/k$, $\theta=\lceil k/4\rceil\delta$, and $\tau=\tau_{2k}=(1-2\sin(\delta/2+\pi/8))^{-1}$. In the normalized first-contact copy for $u\to v$, we have $u=(0,0)$, the other baseline endpoint is $p=(1,0)$, $\|u-v\|=1$, and $T_\theta$ contains no site.

If that arc is retained, take the single edge. Otherwise let $w\to v$ be the retained arc in the same receiving sector, and put $s=\|v-w\|\leq1$ and $d=\|u-w\|$.

In case 2 of the source's proof, where $y_w\leq0$, use the constructed trapezoidal path from $w$ to $u$, of length $L\leq x_w+(2\tau+1)|y_w|$. The bounds for a retained sender below the baseline give

$$
1-L\geq(1-x_w)\bigl(1-(2\tau+1)\tan\delta\bigr)>0,
\qquad s\leq (1-x_w)\sec(\theta+\delta).
$$

Thus $s$ fits within $\rho_k(1-L)$ if $\rho_k\geq\sec(\theta+\delta)/(1-(2\tau+1)\tan\delta)$.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §4, Lemma 12 and Figure 6, pp. 62:10–62:11. The statement is the grid-ray-free, compatible-priority special case of Lemma 12, which is stated for every finite point set. For the sector convention and consistent ties see §§1–2, pp. 62:1–62:4; for the grid and first-contact construction see §3, Definition 9, p. 62:7. The intermediate paths come from Lemmas 10–11, pp. 62:7–62:10.
