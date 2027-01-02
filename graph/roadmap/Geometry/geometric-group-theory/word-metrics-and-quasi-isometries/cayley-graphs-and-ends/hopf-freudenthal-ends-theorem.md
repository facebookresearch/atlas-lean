# Hopf–Freudenthal theorem on the number of ends

For every finitely generated group $G$, the number of ends satisfies $e(G) \in \{0, 1, 2, \infty\}$. Moreover, $e(G) = 0$ if and only if $G$ is finite, and $e(G) = 2$ if and only if $G$ is virtually $\mathbb{Z}$.

Let $G$ be a finitely generated group with finite generating set $S$. Because $G$ acts transitively by graph automorphisms on its locally finite Cayley graph $X = \operatorname{Cay}(G, S)$, the end space $\operatorname{Ends}(G)$ satisfies a strict dichotomy.

**Theorem (Hopf–Freudenthal).** Let $G$ be a finitely generated group. Then

$$
e(G) \in \{0, 1, 2, \infty\}.
$$

Furthermore:

1. $e(G) = 0$ if and only if $G$ is finite.
2. $e(G) = 2$ if and only if $G$ contains an infinite cyclic subgroup of finite index (equivalently $G$ is quasi-isometric to $\mathbb{Z}$).
3. If $e(G) \ge 3$, then $\operatorname{Ends}(G)$ is infinite (in fact contains a Cantor set, hence has cardinality $2^{\aleph_0}$).

**Proof outline.** If $3 \le e(G) < \infty$, choose a finite ball $B$ around $1$ whose complement has $k = e(G) \ge 3$ unbounded components $U_1, \dots, U_k$. Selecting $g \in G$ translating $B$ deep inside $U_1$ so that $gB \cap B = \emptyset$ and $gB \subseteq U_1$, the connected set $X \setminus U_1$ lies in a single component of $X \setminus gB$; thus $X \setminus (B \cup gB)$ has at least $(k - 1) + (k - 1) = 2k - 2 > k$ unbounded components, contradicting $e(G) = k$. For $e(G) = 2$, the index-at-most-2 subgroup fixing both ends maps onto $\mathbb{Z}$ with finite kernel, so it acts properly and cocompactly by translations on an abstract line, yielding a quasi-isometry to $\mathbb{Z}$; in general $X$ contains no geodesic line that this subgroup preserves.

## Depends on

- [Space of ends of a finitely generated group](ends-of-a-finitely-generated-group.md)
- [Quasi-isometry invariance of the space of ends](quasi-isometry-invariance-of-ends.md)
- [A finitely generated group is quasi-isometric to Z if and only if it is virtually Z](../../actions-and-coarse-geometry/quasi-isometric-groups/quasi-isometric-rigidity-of-the-integers.md)
- [A finitely generated group is quasi-isometric to a finite group if and only if it is finite](../../actions-and-coarse-geometry/quasi-isometric-groups/groups-quasi-isometric-to-a-finite-group.md)
- [One-ended groups](../../hyperbolic-groups/is-one-ended.md)

## Proof depends on

- [Space of ends of a finitely generated group](ends-of-a-finitely-generated-group.md)
- [Quasi-isometry invariance of the space of ends](quasi-isometry-invariance-of-ends.md)
- [A finitely generated group is quasi-isometric to Z if and only if it is virtually Z](../../actions-and-coarse-geometry/quasi-isometric-groups/quasi-isometric-rigidity-of-the-integers.md)
- [A finitely generated group is quasi-isometric to a finite group if and only if it is finite](../../actions-and-coarse-geometry/quasi-isometric-groups/groups-quasi-isometric-to-a-finite-group.md)

## Sources

- Heinz Hopf, *Enden offener Räume und unendliche diskontinuierliche Gruppen*, Commentarii Mathematici Helvetici 16 (1944), 81–100, [DOI 10.1007/BF02568567](https://doi.org/10.1007/BF02568567).
- Hans Freudenthal, *Über die Enden diskreter Räume und Gruppen*, Commentarii Mathematici Helvetici 17 (1945), 1–38, [DOI 10.1007/BF02566233](https://doi.org/10.1007/BF02566233).
- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter I.8, Theorem I.8.32.
