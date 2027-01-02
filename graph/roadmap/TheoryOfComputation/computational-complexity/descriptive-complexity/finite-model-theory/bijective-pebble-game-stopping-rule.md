# A one-sided stopping rule for the bijective pebble game

Let $G$ and $H$ be [finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md) of the same positive order, and let $k\ge 2$ be an integer. Use the joint [Weisfeiler–Leman colors of ordered $k$-tuples](../../../complexity-classes/weisfeiler-leman-complexity/tuple-color-2.md), with repeated vertices allowed. Let $s$ be the least nonnegative integer such that any two tuples in $G$ of the same round-$s$ color also have the same round-$(s+1)$ color. No stability condition is imposed on $H$.

In the bijective pebble game, each of $k+1$ numbered slots is empty or holds a pair of vertices, one from each graph. Spoiler selects a slot and clears it. Duplicator announces a bijection from the vertices of $G$ to those of $H$. Spoiler chooses a vertex of $G$, and the selected slot receives that vertex and its image. Duplicator wins by maintaining the following condition initially and after every move, for arbitrarily long play: for every two occupied slots, their vertices in $G$ are equal exactly when their vertices in $H$ are equal, and adjacent exactly when their vertices in $H$ are adjacent.

Suppose $j$ slots are occupied, where $0\le j\le k$. List their pairs in slot order. Duplicator has a winning strategy from this position if and only if the two lists of vertices extend to ordered $k$-tuples of the same round-$(s+k+1)$ color. For $j=0$ this asks only that the graphs share at least one color at that round.

## Depends on

- [Finite simple graphs on `Fin n`](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [`k`-dimensional Weisfeiler–Leman tuple coloring](../../../complexity-classes/weisfeiler-leman-complexity/tuple-color-2.md)

## Proof depends on

- [Tuple histogram](../../../complexity-classes/weisfeiler-leman-complexity/tuple-histogram.md)

## Expansion

The remaining ingredients are the bijection criterion for equality of finite multisets of replacement vectors and the stability criterion for the color partition on the two sets of tuples together.

## Sources

- The graph and color conventions are those of `Graph`, `TupleColor`, `tupleColor` and `tupleHistogram` in `library/CSLibExt/Computability/WLIdentification.lean` (lines 53–89). The stopping rule is derived here.
