# Courcelle's theorem: linear-time $\mathrm{MSO}_2$ model checking on bounded treewidth

Every graph property definable by a fixed sentence $\varphi$ in $\mathrm{MSO}_2$ (or $\mathrm{CMSO}_2$) is decidable in linear time $f(|\varphi|, k) \cdot (|V| + |E|)$ on graphs of treewidth at most $k$, making all $\mathrm{MSO}_2$-definable properties fixed-parameter tractable by treewidth.

## Statement

For every closed $\mathrm{MSO}_2$ (or $\mathrm{CMSO}_2$) sentence $\varphi$ and every integer $k \ge 0$, there exists a computable constant $f(|\varphi|, k)$ such that deciding whether a finite graph $G = (V, E)$ with $\operatorname{tw}(G) \le k$ satisfies $\mathcal{I}(G) \models \varphi$ can be done in deterministic time

$$
f(|\varphi|, k) \cdot (|V| + |E|).
$$

In particular, $3$-Coloring, Hamiltonian Cycle, connectivity, and $H$-minor containment (for any fixed graph $H$) are solvable in linear FPT time parameterized by treewidth (the dependence $f(|\varphi|, k)$ is in general an iterated exponential tower of height determined by the quantifier alternation depth of $\varphi$).

## Expansion

The remaining prerequisites are:

1. **Graph encoding.** For fixed $k$, an encoding of a graph $G$ with a given decomposition of width at most $k$ as a ranked binary parse tree $T$, computable in time linear in the combined input size. The alphabet $\Sigma_k$ of size $2^{O(k^2)}$ must cover leaves, vertex and edge introductions, forgets and joins with at most $k+1$ boundary labels. The decoded graph must be isomorphic to $G$, with each edge introduced exactly once. The required size bound is $O(1+(k+1)|V|)$ nodes, including width zero and the empty graph.
2. **Incidence and counting.** An effective $\mathrm{WS}2\mathrm{S}$ definition of the tuples of position and label sets coding valid parse trees whose decoded incidence structures satisfy $\varphi$. This includes vertex and edge identity across joins, quantification over both sorts and their subsets, and the predicates $|X| \equiv p \pmod q$ for vertex or edge sets $X$, integers $q>0$ and $0\le p<q$.
3. **Parameter dependence.** Computable bounds in $|\varphi|$ and $k$ on the construction time and size of the deterministic tree automaton, including the dependence of the tower height on quantifier alternation depth.
4. **Time bound.** Compatible input representations and a deterministic cost model for the graph, decomposition and tree, with linear total cost for fixed parameters, including the cost of obtaining the decomposition. The bound needs an explicit convention for the empty input.
5. **Applications.** Fixed $\mathrm{MSO}_2$ sentences characterizing $3$-colorability, Hamiltonian Cycle, connectivity and, for each fixed $H$, containment of $H$ as a minor.

## Depends on

- [Finite simple graph](../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Tree-decomposition](../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)
- [Monadic second-order logic $\mathrm{MSO}_2$ on graphs](monadic-second-order-logic-mso2-on-graphs.md): incidence structures and the counting extension $\mathrm{CMSO}_2$.
- [Fixed-parameter tractable problems](../../complexity-classes/parameterized-complexity/fpt.md)
- [Feasible GRAPH COLORING instances](../../np-completeness/graph-coloring-and-partitioning/colorings-and-partitions-into-cliques-and-subgraphs/graph-coloring/graph-coloring-feasible.md): proper colorings with three colors.
- [Feasible HAMILTONIAN CYCLE (UNDIRECTED) instances](../../np-completeness/paths-cycles-and-subgraphs/hamiltonian-longest-and-induced-cycles-and-tours/undirected-hamiltonian-cycle/hamiltonian-cycle-undirected-feasible.md): spanning cycles on at least three vertices.
- [Vertices reachable from a vertex](../../../GraphTheory/paths-cycles-connectivity/reachability-and-connectedness/reachable-finset.md): reachability in finite graphs.
- [Graph minor relation](../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)

## Proof depends on

- [Bodlaender's linear-time FPT algorithm for treewidth](bodlaender-linear-time-treewidth.md): a decomposition of width at most $k$ under the treewidth promise.
- [Nice tree decompositions](../../../ComputerScience/dynamic-programming/tree-decomposition-dynamic-programming/nice-tree-decomposition.md): leaf, introduce-vertex, forget and join nodes, with empty root and leaf bags.
- [Bottom-up finite tree automata](../../omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md): ranked trees, runs and acceptance.
- [Weak monadic second-order logic of $k$ successors](../../omega-automata-and-games/logic-and-tree-automata/weak-monadic-second-order-logic-of-k-successors.md): the two-successor language and its finite-set semantics.
- [The WS$k$S-definable tree languages are the recognizable ones](../../omega-automata-and-games/logic-and-tree-automata/wsks-definable-tree-languages-are-the-recognizable-ones.md): effective recognition of $\mathrm{WS}2\mathrm{S}$-definable tree languages (Thatcher–Wright and Doner).
- [Determinization, closure and decision properties of regular tree languages](../../omega-automata-and-games/logic-and-tree-automata/determinization-closure-and-decision-properties.md): determinization and linear-time membership for deterministic automata.

## Background

- [Dynamic Courcelle's theorem: maintaining any fixed CMSO2 property on graphs of bounded treewidth](../../complexity-classes/catalytic-space-and-tree-evaluation/treewidth-approximation-and-dynamic-treewidth/dynamic-courcelle-theorem-cmso2.md): Dynamic variant maintaining a fixed $\mathrm{CMSO}_2$ property under edge updates.

## Sources

- B. Courcelle, "The monadic second-order logic of graphs. I. Recognizable sets of finite graphs", *Information and Computation* 85(1):12–75, 1990, Theorem 4.4 (not read; unverified), [https://doi.org/10.1016/0890-5401(90)90043-H](https://doi.org/10.1016/0890-5401(90)90043-H).
- M. Cygan et al., *Parameterized Algorithms*, Springer, 2015, Section 7.4 (not read; unverified), [https://doi.org/10.1007/978-3-319-21275-3](https://doi.org/10.1007/978-3-319-21275-3).
