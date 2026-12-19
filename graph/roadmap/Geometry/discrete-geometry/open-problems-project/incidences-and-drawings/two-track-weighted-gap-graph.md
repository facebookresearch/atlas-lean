# Kaiser's weighted gap graph for two interval tracks

Let $\mathcal H$ be a finite family of separated 2-intervals. For this construction each member $I$ has a nonempty closed segment $I^r$ strictly inside the unit interval of each track $r\in\{1,2\}$. Fix an integer $n\ge 1$. A pair $z=(z^1,z^2)\in S^n\times S^n$ specifies $n$ candidate piercing points on each track. Here $S^n$ is the unit sphere in $\mathbb R^{n+1}$. On track $r$ the cut positions are

$$
g_j^r=\sum_{h=0}^{j-1}(z_h^r)^2 \qquad (1\le j\le n).
$$

Put $g_0^r=0$ and $g_{n+1}^r=1$. The $n+1$ open gaps are $L_j^r=(g_j^r,g_{j+1}^r)$, for $0\le j\le n$; a gap of length zero is empty. Write $C_r=\{g_1^r,\ldots,g_n^r\}$ for the candidate set, without the two auxiliary endpoints unless they occur as cuts.

The **weighted gap graph** $M(z)$ is bipartite. Its vertices on side $r$ are the gap labels $(r,j)$. A member $I$ *escapes through* $(i,j)$ if $I^1\subseteq L_i^1$ and $I^2\subseteq L_j^2$. For this gap pair give each escaping member the smaller of its two distances from the cuts:

$$
\min\{\operatorname{dist}(I^1,C_1),\operatorname{dist}(I^2,C_2)\}.
$$

Here distance is the minimum of $|s-t|$ over a segment point $s$ and a cut point $t$ on the same track. Let $w_{ij}$ be the maximum of these values, or zero if no member escapes through $(i,j)$. Join $(1,i)$ to $(2,j)$ exactly when $w_{ij}>0$, with edge weight $w_{ij}$. Thus an edge records a member missed by the cuts on both tracks.

## Depends on

- [Separated 2-intervals and their transversals](separated-two-intervals.md).

## Proof depends on

None; this is a definition.

## Sources

- T. Kaiser, [*Transversals of d-Intervals*](https://doi.org/10.1007/PL00009315), *Discrete & Computational Geometry* **18** (1997), pp. 197–198 (the sphere coordinates and cuts) and §3, p. 201 (the gaps, weights and partite graph), specialized to two tracks and a finite family.
