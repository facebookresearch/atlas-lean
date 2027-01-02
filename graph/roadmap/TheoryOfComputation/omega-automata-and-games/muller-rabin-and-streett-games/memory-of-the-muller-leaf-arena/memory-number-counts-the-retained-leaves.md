# The memory number counts the retained leaves of the Zielonka tree

Let $C$ be a finite set of colors and let $\mathcal F\subseteq 2^C$. For a node $u$ of the [Zielonka tree](../zielonka-tree-of-a-muller-condition.md) $T_{\mathcal F}$, write $S(u)$ for its label and $m(u)$ for the memory number of the subtree at $u$. Call $u$ accepting if $S(u)\in\mathcal F$ and rejecting otherwise.

Keep the root of $T_{\mathcal F}$. For each accepting node that is kept, keep all its children. For each rejecting node with children that is kept, keep exactly one child $v$, one for which $m(v)$ is greatest. Then the tree of the kept nodes has exactly $m_{\mathcal F}$ leaves, however the ties between children are resolved, and its leaves are leaves of $T_{\mathcal F}$. Nodes are counted, not labels: several leaves may carry the same label.

## Depends on

- [Zielonka tree of a Muller condition](../zielonka-tree-of-a-muller-condition.md)

## Proof depends on

None.

## Expansion

- Source check: compare the memory number with Definition 3.2 of *Games on Graphs*.

## Related topics

- [Leaf arena of a Muller condition](../muller-leaf-arena.md), whose retained tree is the tree of the kept nodes

## Sources

- N. Fijalkow and F. Horn, *Regular games*, Definitions 3.1 and 3.2, in N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026 (numbering of arXiv:2305.10546v2), for the Zielonka tree and the memory number. The statement is derived here.
