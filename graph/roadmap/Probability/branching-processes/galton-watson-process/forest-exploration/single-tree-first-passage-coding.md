# Single-tree first-passage coding in preorder and breadth-first order

Fix an integer $n\ge 1$. A rooted plane tree is a rooted tree with a linear order on the children of each vertex, regarded here as a forest with one root. Choose one of two ways to enumerate its vertices: preorder lists the root and then recursively lists each child subtree in child order; breadth-first order starts with the root alone in a queue, repeatedly removes and lists the front vertex, and appends its children at the back in child order. For a tree with $n$ vertices, let $x_j$ be the number of children of the $j$th listed vertex, for $1\le j\le n$.

For either fixed order, the map from the tree to $(x_1,\ldots,x_n)$ is a bijection from rooted plane trees with $n$ vertices, taken up to isomorphisms that preserve the root and all child orders, to sequences of $n$ nonnegative integers for which the walk

$$W_0=0,\qquad W_j=\sum_{h=1}^j(x_h-1)\quad(1\le j\le n)$$

satisfies $W_j\ge 0$ at every integer time $0\le j<n$ and $W_n=-1$.

## Depends on

- [Rooted forest in left-child right-sibling form](../../../../ComputerScience/approximation-algorithms/double-tree-approximation-for-metric-tsp/forest.md)
- [Preorder of a forest](../../../../ComputerScience/approximation-algorithms/double-tree-approximation-for-metric-tsp/preorder.md)
- [Breadth-first forest queue and offspring code](offspring-law-under-forest-exploration.md)

## Proof depends on

None.

## Sources

- J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer (2006), doi:10.1007/b11601500, §6.2, Figure 6.1 and the preceding discussion, pp. 126–127; Lemma 6.3, equation (6.16), and the immediately following breadth-first and queue-discipline discussion, pp. 128–129. Page numbers refer to the [author's full text](https://www.stat.berkeley.edu/~aldous/206-Exch/Papers/pitman_CSP.pdf).
