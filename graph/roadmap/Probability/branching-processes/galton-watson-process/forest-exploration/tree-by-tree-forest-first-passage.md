# First-passage levels of a finite forest explored tree by tree

Let $k\ge1$ and let $F=(T_1,\ldots,T_k)$ be a finite ordered forest of rooted plane trees, of sizes $n_1,\ldots,n_k$ and total size $n=n_1+\cdots+n_k$. Visit the trees in order, finishing each tree before starting the next. Within each tree, use depth-first search in preorder, or breadth-first search, taking children in their plane order. Let $x_j$ be the number of children of vertex $j$ in this traversal, and set

$$S_0=k,\qquad S_j=k+\sum_{h=1}^j(x_h-1)\quad(1\le j\le n).$$

For $1\le i\le k$, the walk first reaches $k-i$ at $n_1+\cdots+n_i$. In particular, it first reaches zero at $n$.

## Depends on


- [Labelled Galton–Watson trees and projection to generation counts](../ulam-harris-labelled-galton-watson-trees-and-pro.md) (the underlying ordered tree only)
- [First passage of the exploration walk](../../total-progeny-and-the-hitting-time-theorem/is-first-passage.md)
- [Preorder of a forest](../../../../ComputerScience/approximation-algorithms/double-tree-approximation-for-metric-tsp/preorder.md)
- [Breadth-first forest queue and offspring code](offspring-law-under-forest-exploration.md)

## Proof depends on


- [Single-tree first-passage coding in preorder and breadth-first order](single-tree-first-passage-coding.md)

## Sources

- J. Pitman, [*Combinatorial Stochastic Processes*](https://doi.org/10.1007/b11601500), Lecture Notes in Mathematics 1875, Springer, 2006, §6.2, Lemma 6.3 and the paragraph immediately following it, pp. 128–129 in the [author's full text](https://www.stat.berkeley.edu/~aldous/206-Exch/Papers/pitman_CSP.pdf) (the walk there starts at zero and hits $-i$). The [March 2005 chapter draft](https://bibserver.berkeley.edu/csp/march05/006.pdf) numbers the result Lemma 3, p. 8; its discussion after (16) describes the relation to queue disciplines.
