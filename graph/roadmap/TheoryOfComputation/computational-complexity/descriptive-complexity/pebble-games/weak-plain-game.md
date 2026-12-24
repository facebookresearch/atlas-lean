# Weak $k$-pebble equivalence without counting

For an integer $k\ge 2$ take finite nonempty simple undirected graphs $G,H$ with vertex sets
$U,V$, not necessarily of equal size. The position $p\subseteq U\times V$ has at most $k-1$
pairs and starts empty.

1. At size $k-1$, player I selects a pair $(a,b)\in p$ for replacement. At smaller sizes
   there is no selection.
2. Player I chooses either $a'\in U$ or $b'\in V$. Player II supplies the other vertex.
   When a pair was selected, the reply must satisfy
   $\{a,a'\}\in E(G)\iff\{b,b'\}\in E(H)$, where $E$ denotes the edge set.
3. Discard the selected pair, if any, and adjoin $(a',b')$. The **resulting** set must be
   a local isomorphism, matching vertices injectively and preserving adjacency and nonadjacency.

Player II loses on failure to reply or failure of this last test. Write $G\equiv_L^{<k}H$ if
II can avoid losing forever. The pointed version starts with the set of corresponding pairs
of two tuples of the same length less than $k$.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [The plain $k$-pebble game](plain-game.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §5.3, p. 48, steps 1–4 and the winning condition immediately before Theorem 5.20.
