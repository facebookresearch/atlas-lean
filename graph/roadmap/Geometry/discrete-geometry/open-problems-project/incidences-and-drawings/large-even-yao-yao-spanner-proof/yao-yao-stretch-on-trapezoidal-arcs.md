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

Derived here, not stated by the cited sources: To normalize, translate, scale, rotate by a multiple of $\delta$, and reflect if needed. Rotation and reflection preserve the grid; because no site is on a grid ray from another site, the reflection does not change which sites share a half-open sector. Transport the site priorities with the sites.

Derived here, not stated by the cited sources: To justify the first Yao choice, the open critical-arc directions are $(0,\theta)$ with both endpoints on grid rays. The interior directions of the ordinary sector containing $v$ are therefore all critical-arc directions. In those directions a site at distance $r$ first touches the copy on its critical arc at scale $r$. No site in the sector can be closer than $v$ or precede it at equal distance, by first contact and the shared priority. Thus the first Yao step really selects $u\to v$.

If that arc is retained, take the single edge. Otherwise let $w\to v$ be the retained arc in the same receiving sector, and put $s=\|v-w\|\leq1$ and $d=\|u-w\|$.

Derived here, not stated by the cited sources: The two rays at $v$ differ by less than $\delta$, so the sector bound gives $d<1$. In the normalized coordinates write $v=(\cos\alpha,\sin\alpha)$ and $w=v-s(\cos\eta,\sin\eta)$, where $\alpha$ is the direction of $u\to v$ and $\eta$ that of $w\to v$. Reversal adds $\pi=k\delta$, so both directions lie in the same ordinary sector, strictly between $0$ and $\theta$.

Derived here, not stated by the cited sources: For the upper branch $y_w>0$, a sufficient length bound is $d\leq2\sin\delta$. If $x_w\leq0$, bound the norm along the competitor ray between its crossing of $x=0$ and its point at $s=1$ by the larger endpoint norm. Those norms are at most $\sin\delta/\cos\eta$ and $2\sin(\delta/2)$, respectively. If $x_w>0$, then $x_w<1$ and $0<y_w<\sin\theta$; emptiness and $d<1$ give $\|w-p\|\geq1$ and hence $x_w\leq d^2/2$. Projecting perpendicular to $(\cos\eta,\sin\eta)$ gives

$$
\sin(\alpha-\eta)=y_w\cos\eta-x_w\sin\eta
\geq d\cos\bigl(\eta+\arcsin(d/2)\bigr).
$$

Since $d<1$ and $\theta\leq\pi/4+3\delta/4\leq15\pi/56$, the right-hand cosine is at least $\sin(11\pi/168)>1/5$. Thus $d<3/8$ using $\sin\delta<3/40$. Since $d/2<3/16<\sin(11\pi/168)$, this gives $\eta+\arcsin(d/2)<\pi/3$ and the desired bound $d\leq2\sin\delta$. The trapezoidal spanner bound supplies a path of length $L\leq\tau d<1$, so each edge is shorter than $uv$. Its unused normalized length satisfies $1-L\geq1-2\tau\sin\delta>0$, and $s\leq1$ fits within $\rho_k(1-L)$ if $\rho_k\geq(1-2\tau\sin\delta)^{-1}$.

Derived here, not stated by the cited sources: In the lower branch $y_w\leq0$, grid-ray avoidance excludes $y_w=0$. The bounds for a retained sender below the baseline thus give $0<x_w<1$ and $0<\varphi(wp)\leq\delta<\pi/6$, as needed by the short-path lemma. Its non-strict edge bound of $d$ suffices because $d<1$.

Use the constructed trapezoidal path from $w$ to $u$, of length $L\leq x_w+(2\tau+1)|y_w|$. The same coordinate bounds give

$$
1-L\geq(1-x_w)\bigl(1-(2\tau+1)\tan\delta\bigr)>0,
\qquad s\leq (1-x_w)\sec(\theta+\delta).
$$

Thus $s$ fits within $\rho_k(1-L)$ if $\rho_k\geq\sec(\theta+\delta)/(1-(2\tau+1)\tan\delta)$.

Derived here, not stated by the cited sources: Both budgets are positive uniformly for $k\geq42$: $\tau<61/10$, $\sin\delta<3/40$, $\tan\delta<4/53$, and $\theta+\delta\leq7\pi/24<\pi/2$. Induction replaces each edge of the chosen comparison path by a path in the pruned graph, with total length at most $\rho_k L$. Appending the edge $wv$ gives length at most $\rho_k L+s\leq\rho_k$. This also handles the least trapezoidal length: a discarded arc of that length would require a nonempty comparison path of shorter edges. The maximum of the upper- and lower-branch constants is at least $1$ and is $\sqrt{2}+O(k^{-1})$, since the upper constant tends to $1$ and the lower one is $\sec(\pi/4)+O(k^{-1})$. Scaling back proves the bound.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §4, Lemma 12 and Figure 6, pp. 62:10–62:11. The statement is the grid-ray-free, compatible-priority special case of Lemma 12, which is stated for every finite point set. For the sector convention and consistent ties see §§1–2, pp. 62:1–62:4; for the grid and first-contact construction see §3, Definition 9, p. 62:7. The intermediate paths come from Lemmas 10–11, pp. 62:7–62:10.
