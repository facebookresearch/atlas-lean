# Fulek–Pach's linear bound for thrackle edges

If a finite simple graph on $n>3$ vertices has a topological thrackle drawing and has $m$ edges, then

$$
m\le 1.3984\,n.
$$

This is a bound for drawings by arcs, not just straight segments. It is weaker than [Conway's proposed bound](conway-thrackle-edge-counts/conways-question-on-thrackle-edge-counts.md) of $m\le n$.

## Depends on

- [Topological thrackle drawing](topological-thrackle-drawing.md): the one-meeting condition includes the common endpoint of incident edges and a proper crossing for nonincident edges.

## Proof depends on

- [The edge bound for triangle-free thrackles](triangle-free-thrackle-proof/edge-bound.md): this gives the estimate directly if there is no triangle, and the estimate after edge deletion otherwise.
- [Deleting a triangle edge from a thrackle](deleting-a-triangle-edge-from-a-thrackle.md): the deletion step uses the at-most-one-triangle lemma and retains all $n$ vertices.

## Proof outline

In the proof of Theorem 1, Fulek and Pach apply Lemma 2 directly if there is no triangle. If there is a triangle, they remove one edge from it and apply Lemma 2 to the resulting triangle-free thrackle. Restoring the removed edge gives at most $1.3984(n-1)+1<1.3984n$ edges. The deletion itself gives no numerical estimate; that estimate comes from Lemma 2.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), *Graph Drawing and Network Visualization*, GD 2017 proceedings, LNCS 10692 (2018), pp. 160–166: Theorem 1, p. 161, and §3, Lemmas 1–2 and proof of Theorem 1, pp. 162–163.
- [Authors' version, arXiv:1708.08037v1 (PDF)](https://arxiv.org/pdf/1708.08037v1), Theorem 1, p. 1, and §3, Lemmas 1–2 and proof of Theorem 1, pp. 3–4.
