# Even and odd CFI graphs are k-WL equivalent exactly when the treewidth exceeds k

Let $G$ be a finite connected simple graph, and for a vertex $v$ let $E(v)$ be the set of edges at
$v$. For a map $U : V(G) \to \mathbb{Z}/2$, the CFI graph $G_U$ has as vertices the pairs $(v, S)$
of a vertex $v$ of $G$ and a map $S : E(v) \to \mathbb{Z}/2$ with
$\sum_{e \in E(v)} S(e) = U(v)$; two vertices $(u, S)$ and $(v, T)$ are adjacent when $uv$ is an
edge of $G$ and $S(uv) + T(uv) = 0$.

For every natural number $k \ge 1$ and all maps $U, U' : V(G) \to \mathbb{Z}/2$ with
$\sum_{v} U(v) = 0$ and $\sum_{v} U'(v) = 1$, the graphs $G_U$ and $G_{U'}$, with their vertices
numbered in any order, are [$k$-dimensional Weisfeiler–Leman equivalent](equivalent.md) if and only
if $G$ does not have [tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md),
that is, $\mathrm{tw}(G) \ge k + 1$.

Seppelt defines $G_U$ as above and calls $G_0$ and $G_1$ the even and the odd CFI graph of $G$, the
graphs $G_U$ with $\sum_v U(v) = 0$ and with $\sum_v U(v) = 1$, which he takes to be determined up
to isomorphism by that sum (Section 8, p. 82:14). In his proof of Theorem 5 he states that "$G_0$
and $G_1$ are $k$-WL indistinguishable if and only if $\mathrm{tw}\, G \ge k + 1$", with $G$
connected (Section 8, p. 82:15). Lichter, Raßmann and Schweitzer write that "The CFI-construction
[11] assigns to a graph $G$ two CFI-graphs, which are distinguished by $k$-WL if and only if $G$ has
tree-width at most $k$" (Section 5, p. 13:13).

## Depends on

- [Weisfeiler–Leman equivalence](equivalent.md)
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)

## Expansion

Seppelt's argument (Section 8, pp. 82:14–82:15) has two directions. If $\mathrm{tw}(G) \ge k + 1$,
the two graphs are $k$-WL indistinguishable by the Cai–Fürer–Immerman theorem, Dvořák's
characterization of $k$-WL indistinguishability by homomorphism counts from graphs of treewidth at
most $k$, and Neuen's Lemma 4.4. If $\mathrm{tw}(G) \le k$, the numbers of homomorphisms from $G$
to $G_0$ and to $G_1$ differ (his Lemma 23, from Roberson's Corollary 3.7), so Dvořák's
characterization separates them. A good expansion gives each of these results its own page, with
the isomorphism of $G_U$ and $G_{U'}$ when $\sum_v U(v) = \sum_v U'(v)$ (Roberson's Lemma 3.2, as
Seppelt cites it) and the vertex count $|V(G_U)| = \sum_v 2^{\deg(v) - 1}$ for $G$ with at least
two vertices, which Seppelt notes (p. 82:14) and uses after deleting isolated vertices.

## Sources

- T. Seppelt, "An Algorithmic Meta Theorem for Homomorphism Indistinguishability", 49th International Symposium on Mathematical Foundations of Computer Science (MFCS 2024), LIPIcs 306 (2024), 82:1–82:19, Section 8, pp. 82:14–82:15, <https://doi.org/10.4230/LIPIcs.MFCS.2024.82>.
- M. Lichter, S. Raßmann and P. Schweitzer, "Computational Complexity of the Weisfeiler-Leman Dimension", 33rd EACSL Annual Conference on Computer Science Logic (CSL 2025), LIPIcs 326 (2025), 13:1–13:22, Section 5, p. 13:13, <https://doi.org/10.4230/LIPIcs.CSL.2025.13>.
