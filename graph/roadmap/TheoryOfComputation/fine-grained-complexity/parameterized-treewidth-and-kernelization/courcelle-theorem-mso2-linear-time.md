# Courcelle's theorem: linear-time $\mathrm{MSO}_2$ model checking on bounded treewidth

Every graph property definable by a fixed sentence $\varphi$ in $\mathrm{MSO}_2$ (or $\mathrm{CMSO}_2$) is decidable in linear time $f(|\varphi|, k) \cdot (|V| + |E|)$ on graphs of treewidth at most $k$, making all $\mathrm{MSO}_2$-definable properties fixed-parameter tractable by treewidth.

## Statement

For every closed $\mathrm{MSO}_2$ (or $\mathrm{CMSO}_2$) sentence $\varphi$ and every integer $k \ge 0$, there exists a computable constant $f(|\varphi|, k)$ such that deciding whether a finite graph $G = (V, E)$ with $\operatorname{tw}(G) \le k$ satisfies $\mathcal{I}(G) \models \varphi$ can be done in deterministic time

$$
f(|\varphi|, k) \cdot (|V| + |E|).
$$

In particular, $3$-Coloring, Hamiltonian Cycle, connectivity, and $H$-minor containment (for any fixed graph $H$) are solvable in linear FPT time parameterized by treewidth (the dependence $f(|\varphi|, k)$ is in general an iterated exponential tower of height determined by the quantifier alternation depth of $\varphi$).

## Expansion

Factor Courcelle's metatheorem into four modular steps:

1. *Parse-tree encoding of graphs of treewidth $\le k$*: compute a width-$k$ tree decomposition via Bodlaender's algorithm and translate it into a labeled binary tree over a finite alphabet $\Sigma_k$ of size $2^{O(k^2)}$ encoding introduce-vertex, introduce-edge, forget, and join operations on $(k+1)$-boundaried graphs.
2. *MSO interpretation from graphs to parse trees*: translate any $\mathrm{MSO}_2$ sentence $\varphi$ over $\mathcal{I}(G)$ into an $\mathrm{MSO}$ sentence $\hat{\varphi}$ over $\Sigma_k$-labeled binary trees.
3. *Thatcher–Wright / Doner tree-automaton equivalence*: compile $\hat{\varphi}$ inductively on formula structure into a deterministic bottom-up finite tree automaton $\mathcal{A}_{\varphi, k}$ of size depending only on $|\varphi|$ and $k$.
4. *Linear-time evaluation*: evaluate $\mathcal{A}_{\varphi, k}$ bottom-up in $O(|V(T)|) = O(k |V|)$ steps.

## Depends on

- [Tree-decomposition](../../../GraphTheory/planar-graphs-and-minors/graph-minors-and-width-parameters/tree-width/tree-decomposition.md)
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/graph-minors-and-width-parameters/tree-width/has-treewidth-at-most.md)
- [Monadic second-order logic $\mathrm{MSO}_2$ on graphs](monadic-second-order-logic-mso2-on-graphs.md)
- [Fixed-parameter tractable problems](../../complexity-classes/parameterized-complexity/fpt.md)

## Proof depends on

- [Tree-decomposition](../../../GraphTheory/planar-graphs-and-minors/graph-minors-and-width-parameters/tree-width/tree-decomposition.md)
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/graph-minors-and-width-parameters/tree-width/has-treewidth-at-most.md)
- [Monadic second-order logic $\mathrm{MSO}_2$ on graphs](monadic-second-order-logic-mso2-on-graphs.md)
- [Bodlaender's linear-time FPT algorithm for treewidth](bodlaender-linear-time-treewidth.md)
- [Fixed-parameter tractable problems](../../complexity-classes/parameterized-complexity/fpt.md)

## Background

- [Dynamic Courcelle's theorem: maintaining any fixed CMSO2 property on graphs of bounded treewidth](../../complexity-classes/catalytic-space-and-tree-evaluation/treewidth-approximation-and-dynamic-treewidth/dynamic-courcelle-theorem-cmso2.md): Dynamic variant maintaining a fixed $\mathrm{CMSO}_2$ property under edge updates.

## Sources

- B. Courcelle, "The monadic second-order logic of graphs. I. Recognizable sets of finite graphs", *Information and Computation* 85(1):12–75, 1990, Theorem 4.4, [https://doi.org/10.1016/0890-5401(90)90043-H](https://doi.org/10.1016/0890-5401(90)90043-H).
- M. Cygan et al., *Parameterized Algorithms*, Springer, 2015, Section 7.4, [https://doi.org/10.1007/978-3-319-21275-3](https://doi.org/10.1007/978-3-319-21275-3).
