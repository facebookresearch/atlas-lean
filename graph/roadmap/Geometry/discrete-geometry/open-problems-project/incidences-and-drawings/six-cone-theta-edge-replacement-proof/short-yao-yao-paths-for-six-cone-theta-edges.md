# Short Yao–Yao paths for six-cone Theta edges

Fix a finite set $P$ of distinct planar points and an integer $m\ge6$. Use a common positive horizontal starting ray and sectors that include their clockwise boundary and exclude their counterclockwise boundary. For each directed edge $a\to b$ of the six-cone Theta graph on $P$, there is an undirected path from $a$ to $b$ in $YY_{6m}(P)$ of Euclidean length at most $5.832\,|ab|$.

## Depends on

- [The six-cone Theta graph](../six-cone-theta-graph.md): the arcs, the cones and the triangles $T(a,b)$.
- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md). The $6m$-cone grid refines the six-cone grid, with $m$ fine sectors per Theta sector. Both Yao passes use Euclidean distance and choose one minimum when tied.

## Proof depends on

- The stretch bound $2$ for the six-cone Theta graph with ties broken, for every finite point set, which Bauer and Damian quote from Bonichon et al. as their Theorem 1, used in Bauer and Damian's Theorem 7 for a closest Theta edge in the induction base case, and in their Lemma 4.
- Bauer and Damian's Lemmas 3–6 bound the lengths of the Theta detours around the surviving Yao edge: [Lemma 3](theta-detour-from-a-yao-neighbour.md), [Lemma 4](theta-path-for-an-incoming-edge-from-a-far-cone.md), [Lemma 5](theta-path-for-an-incoming-edge-from-the-second-cone.md) and [Lemma 6](theta-path-for-an-incoming-edge-from-the-sixth-cone.md). Lemmas 3, 5 and 6, and the proof of Theorem 7 in the cases of Lemma 4, show that their individual Theta edges are strictly shorter than the original $ab$.
- The four geometric cases in their proof of Theorem 7 bound the concatenated replacement by the stated factor for $m\ge6$.
- Not covered by the lemma statements: Lemmas 3, 5 and 6 are stated for an edge $a\to b$ below the bisector of $C_{\Theta1}(a)$, while the proof of Theorem 7 applies them to an edge "along or below" the bisector and treats an edge above it as "symmetric with respect to the bisector" (§3, p. 6). The case of an edge along the bisector is therefore not covered by the stated lemmas, and the source does not discuss that a reflection in the bisector exchanges the included and the excluded bounding ray of the half-open cones.

## Expansion

A good expansion adds a page stating the stretch bound $2$ for the six-cone Theta graph with ties broken, for every finite point set, on a settling source. It also covers an edge $a\to b$ along the bisector of $C_{\Theta1}(a)$, by versions of Lemmas 3, 5 and 6 stated for an edge on or below the bisector, and the case above the bisector under the half-open convention, where a reflection in the bisector exchanges the included and the excluded bounding ray.

## Status

As of 14 December 2026, Bonichon, Gavoille, Hanusse and Ilcinkas (WG 2010, LNCS 6410, pp. 266–278, and the HAL report hal-00454565v1) state the stretch bound $2$ only for non-degenerate point sets and for the graph with every closest arc (issue #43915); for the graph with ties broken and every finite point set the bound is known only as Bauer and Damian (SODA 2013, read as arXiv:1206.3628v1) quote it as their Theorem 1. The related bound for non-degenerate point sets, with closed cones and every closest arc, is on the page [The six-cone Theta graph with every closest arc is a 2-spanner for non-degenerate point sets](../six-cone-theta-stretch-factor.md); it is not the bound used here: the graph used here has ties broken and half-open cones, and a path in the every-closest-arc graph with closed cones need not lie in it.

## Sources

- M. Bauer and M. Damian, *An Infinite Class of Sparse-Yao Spanners*, SODA 2013, pp. 184–196 ([author version, arXiv:1206.3628v1](https://arxiv.org/abs/1206.3628v1), the version read), §1–1.1, Theorem 1, Lemmas 3–6, and §3, Theorem 7 and equation (3).
- N. Bonichon, C. Gavoille, N. Hanusse and D. Ilcinkas, *Connections between Theta-Graphs, Delaunay Triangulations, and Orthogonal Surfaces*, WG 2010, LNCS 6410, pp. 266–278 ([doi:10.1007/978-3-642-16926-7_25](https://doi.org/10.1007/978-3-642-16926-7_25)) and the [HAL report hal-00454565v1](https://inria.hal.science/hal-00454565/document), for the stretch bound in the status line.
