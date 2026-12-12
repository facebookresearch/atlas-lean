# Edmonds' disjoint arborescences theorem

A finite directed graph with root $r$ contains $k$ pairwise arc-disjoint spanning out-arborescences rooted at $r$ if and only if every nonempty vertex subset excluding $r$ has at least $k$ entering arcs.

Let $D = (V, A)$ be a finite directed multigraph, let $r \in V$ be a root vertex, and let $k \ge 0$ be an integer. A **spanning $r$-arborescence** (or spanning out-arborescence rooted at $r$) is a spanning arc subset $B \subseteq A$ such that no arc of $B$ enters $r$, exactly one arc of $B$ enters every other vertex, and every vertex is reachable from $r$ along arcs of $B$.

Then $D$ contains $k$ pairwise arc-disjoint spanning $r$-arborescences if and only if

$$
|\delta^{\mathrm{in}}(U)| \ge k \qquad \text{for every nonempty } U \subseteq V \setminus \{r\}.
$$

Equivalently, in the extended natural numbers, the supremum of the integers $k \ge 0$ for which $k$ pairwise arc-disjoint spanning $r$-arborescences exist equals the infimum of $|\delta^{\mathrm{in}}(U)|$ over all nonempty $U \subseteq V \setminus \{r\}$. Both sides are $+\infty$ when $V = \{r\}$: the empty arc set is then a spanning $r$-arborescence, any finite family of copies of it is pairwise arc-disjoint, and there is no largest such $k$.

## Proof idea

Necessity is immediate: every spanning $r$-arborescence contains at least one arc entering every nonempty $U \subseteq V \setminus \{r\}$. For sufficiency (Lovász's 1976 proof), induct on $k \ge 1$. Grow an $r$-arborescence $T$ on a vertex set $F \ni r$ while maintaining the invariant that in $D' = D \setminus E(T)$, every nonempty $U \subseteq V \setminus \{r\}$ has $|\delta^{{\mathrm{in}}}_{D'}(U)| \ge k - 1$ and every nonempty $U \subseteq V \setminus F$ has $|\delta^{{\mathrm{in}}}_{D'}(U)| \ge k$. While $F \ne V$, if some arc leaving $F$ enters no set $U \subseteq V \setminus \{r\}$ with $|\delta^{{\mathrm{in}}}_{D'}(U)| = k - 1$ and $U \setminus F \ne \emptyset$, add it to $T$. Otherwise, choose an inclusion-minimal set $U^*$ with $r \notin U^*$, $U^* \setminus F \ne \emptyset$, and $|\delta^{{\mathrm{in}}}_{D'}(U^*)| = k - 1$; since $|\delta^{{\mathrm{in}}}_{D'}(U^* \setminus F)| \ge k$, there is an arc $a = (u, v) \in E(D')$ with $u \in F \cap U^*$ and $v \in U^* \setminus F$, and submodularity of $|\delta^{{\mathrm{in}}}_{D'}(\cdot)|$ guarantees that $a$ enters no tight set $W$ with $W \setminus F \ne \emptyset$. Adding $a$ to $T$ preserves the invariant until $F = V$, producing one spanning $r$-arborescence and reducing $k$ to $k - 1$.

## Expansion

Statement prerequisites:

- [Spanning out-arborescences as rooted trees](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/optimum-arborescences-and-branchings/is-branching-some-iff-is-rooted-tree.md)

Proof prerequisites:

- [Spanning out-arborescences as rooted trees](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/optimum-arborescences-and-branchings/is-branching-some-iff-is-rooted-tree.md)

## Sources

- J. Edmonds, "Edge-disjoint branchings", in *Combinatorial Algorithms* (R. Rustin, ed.), Algorithmics Press, 1973, 91–96, Theorem 1.
- L. Lovász, "On two minimax theorems in graph", *Journal of Combinatorial Theory, Series B* 21(2) (1976), 96–103, Theorem 2, <https://doi.org/10.1016/0095-8956(76)90049-6>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, §53.1, Theorem 53.1, <https://link.springer.com/book/9783540443896>
