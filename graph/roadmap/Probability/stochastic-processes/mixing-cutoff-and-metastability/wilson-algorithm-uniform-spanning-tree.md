# Wilson's algorithm samples uniform spanning trees

Building a tree from the loop erasures of successive independent network random walks, each stopped on hitting the current tree, produces an exactly uniform weighted spanning tree.

**Theorem (Wilson's algorithm).** Let $G=(V,E)$ be a finite connected graph with positive edge conductances $(c(e))_{e\in E}$, let $r\in V$ be a root, and let $v_1,\dots,v_{|V|-1}$ be any enumeration of $V\setminus\{r\}$. Set $T_0=\{r\}$. For $i=1,\dots,|V|-1$, if $v_i\notin T_{i-1}$ run a fresh network random walk (stepping from $x$ to $y$ with probability $c(xy)/\sum_{z}c(xz)$), independent of the walks run before, from $v_i$ until it first hits the vertex set of $T_{i-1}$, erase its loops chronologically, and let $T_i$ be $T_{i-1}$ together with the resulting path; otherwise set $T_i=T_{i-1}$. Then $T=T_{|V|-1}$ is a spanning tree of $G$ and, for every spanning tree $t$,

$$\Pr(T=t)=\frac{\prod_{e\in t}c(e)}{\sum_{t'}\prod_{e\in t'}c(e)},$$

the sum running over all spanning trees $t'$ of $G$; in particular the law of $T$ does not depend on the enumeration.

## Expansion

Represent the walk through independent stacks of random arrows at each vertex, so that the algorithm pops cycles from the stacks. Prove the cycle-popping lemma: the set of popped cycles and the final tree do not depend on the order of popping. Show that the probability of any configuration of popped cycles and final tree factorizes, which yields the weighted uniform law. Relate the expected running time to commute times through the Green function.

## Depends on

- [Spanning Trees](../../random-walks/free-spanning-forests/spanning-trees.md)

## Proof depends on

- [Spanning Trees](../../random-walks/free-spanning-forests/spanning-trees.md)
- [Kirchhoff's effective resistance formula, weighted](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/effective-resistance-and-electrical-networks/kirchhoff-effective-resistance-formula-weighted.md)

## Sources

- D. B. Wilson, Generating random spanning trees more quickly than the cover time, Proceedings of the 28th Annual ACM Symposium on Theory of Computing (1996), 296-303, <https://doi.org/10.1145/237814.237880>.
- R. Lyons and Y. Peres, Probability on Trees and Networks, Cambridge University Press (2016), Chapter 4, Section 4.1, <https://doi.org/10.1017/9781316672815>.
