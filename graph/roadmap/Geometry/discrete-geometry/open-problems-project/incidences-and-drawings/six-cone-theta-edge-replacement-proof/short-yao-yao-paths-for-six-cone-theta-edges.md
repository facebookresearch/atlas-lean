# Short Yao–Yao paths for six-cone Theta edges

Fix a finite set $P$ of distinct planar points and an integer $m\ge6$. Use a common positive horizontal starting ray and sectors that include their clockwise boundary and exclude their counterclockwise boundary. For each directed edge $a\to b$ of the six-cone Theta graph on $P$, there is an undirected path from $a$ to $b$ in $YY_{6m}(P)$ of Euclidean length at most $5.832\|a-b\|$.

## Depends on

- [The six-cone Theta graph](../six-cone-theta-graph.md): the arcs, the cones and the triangles $T(a,b)$.
- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md). The $6m$-cone grid refines the six-cone grid, with $m$ fine sectors per Theta sector. Both Yao passes use Euclidean distance and choose one minimum when tied.

## Proof depends on

- The stretch bound $2$ for the six-cone Theta graph with ties broken, for every finite point set, which Bauer and Damian quote from Bonichon et al. as their Theorem 1, used in Bauer and Damian's Theorem 7 for a closest Theta edge in the induction base case, and in their Lemma 4. [The six-cone Theta graph with every closest arc is a 2-spanner for non-degenerate point sets](../six-cone-theta-stretch-factor.md) is the settled special case.
- Bauer and Damian's Lemmas 3–6 bound the lengths of the Theta detours around the surviving Yao edge: [Lemma 3](theta-detour-from-a-yao-neighbour.md), [Lemma 4](theta-path-for-an-incoming-edge-from-a-far-cone.md), [Lemma 5](theta-path-for-an-incoming-edge-from-the-second-cone.md) and [Lemma 6](theta-path-for-an-incoming-edge-from-the-sixth-cone.md). Lemmas 3, 5 and 6, and the proof of Theorem 7 in the cases of Lemma 4, show that their individual Theta edges are strictly shorter than the original $ab$.
- The four geometric cases in their proof of Theorem 7 bound the concatenated replacement by the stated factor for $m\ge6$.

## Expansion

A good expansion adds a page stating the stretch bound $2$ for the six-cone Theta graph with ties broken, for every finite point set, on a settling source.

## Status

As of 12 December 2026 the version of Bonichon et al. read states the stretch bound $2$ only for non-degenerate point sets and for the graph with every closest arc (issue #43915); for the graph with ties broken and every finite point set the bound is known here only as Bauer and Damian quote it.

## Sources

- M. Bauer and M. Damian, *An Infinite Class of Sparse-Yao Spanners*, SODA 2013, pp. 184–196 ([author version, arXiv:1206.3628v1](https://arxiv.org/abs/1206.3628v1), the version read), §1–1.1, Theorem 1, Lemmas 3–6, and §3, Theorem 7 and equation (3).
