# van Dantzig's theorem

Every totally disconnected locally compact Hausdorff topological group $G$ possesses a neighborhood basis of the identity consisting of compact open subgroups.

**Theorem (van Dantzig, 1936).** Let $G$ be a totally disconnected locally compact Hausdorff topological group. Then every neighborhood $W$ of the identity $1 \in G$ contains a compact open subgroup $U \le G$. Equivalently, the family of compact open subgroups of $G$ forms a neighborhood basis at $1$.

**Proof outline (following Hewitt–Ross, Theorem II.7.7).** Choose a compact neighborhood $N$ of $1$ in $G$. As a compact Hausdorff totally disconnected space, $N$ is zero-dimensional (every connected component equals its quasi-component, the intersection of all clopen neighborhoods), so there exists a subset $K \subseteq N$ that is clopen in $N$ and satisfies $1 \in K \subseteq \mathrm{int}_G(N) \cap W$. Since $K$ is open in $N$ and contained in $\mathrm{int}_G(N)$, $K$ is open in $G$; since $K$ is closed in compact $N$, $K$ is compact in $G$. By compactness of $K$ and continuity of multiplication, there exists a symmetric open neighborhood $V$ of $1$ with $K V \subseteq K$; by induction $K V^n \subseteq K$ for all $n \ge 1$. Then $U = \bigcup_{n \ge 1} V^n$ is an open (hence closed) subgroup contained in the compact set $K$, so $U$ is a compact open subgroup with $U \subseteq K \subseteq W$.

## Depends on

- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Subgroup](../../../group-basics/subgroup.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Subgroup](../../../group-basics/subgroup.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)

## Sources

- George A. Willis, *The scale and tidy subgroups for endomorphisms of totally disconnected locally compact groups*, Math. Ann. 361 (2015), 403–442, [DOI 10.1007/s00208-014-1074-y](https://doi.org/10.1007/s00208-014-1074-y); [arXiv:1312.1506v1](https://arxiv.org/abs/1312.1506v1), Section 2, Theorem 2.1.
- Edwin Hewitt and Kenneth A. Ross, *Abstract Harmonic Analysis, Vol. I*, 2nd ed., Grundlehren der mathematischen Wissenschaften 115, Springer (1979), Theorem II.7.7, [DOI 10.1007/978-1-4419-8638-2](https://doi.org/10.1007/978-1-4419-8638-2).
- David van Dantzig, *Zur topologischen Algebra. III. Brouwersche und Cantorsche Gruppen*, Compositio Math. 3 (1936), 408–426.
