# Edge coloring for one palette stage

This construction is stated as defined in OpenAI's ten-proofs formal development at revision 94bc0feb, which is unrefereed. Start with a complete graph on $V$ whose edges have colors in $[N-t]$. For each old edge color choose a proper vertex labeling by $[j]$ of the graph formed by its edges. Here $[k]=\{0,\ldots,k-1\}$, subtraction is in the natural numbers, and $j\le H$. Take a finite $s$-separated family $\mathcal F$ of $t$-subsets of $[N]$ and a coordinate-covering pair $f,g$ on $[H]^s$.

The new complete graph has vertex set $\mathcal F\times V$ and edge-color set $[N]$. In the block indexed by $P\in\mathcal F$, relabel each old edge color by the chosen bijection $[N-t]\to[N]\setminus P$. Thus $P$ is the set of colors **excluded** from the relabeling, not the colors available to it. For an active color $c\notin P$, write $\ell_{P,c}(u)$ for the old vertex label of $u$ in the color class mapped to $c$.

For an edge between different blocks, put its endpoints $(P,u),(Q,v)$ in increasing order of the fixed enumeration of $\mathcal F$. Take the selected injections $A:[s]\hookrightarrow Q\setminus P$ and $B:[s]\hookrightarrow P\setminus Q$. Form the words $x_i=\ell_{P,A(i)}(u)$ and $y_i=\ell_{Q,B(i)}(v)$, viewing $[j]$ inside $[H]$. Assign the edge color by this rule:

1. If some $i$ satisfies $x_i=f(y)_i$, use $A(i)$ for the least such $i$.
2. Otherwise use $B(i)$ for the least $i$ satisfying $y_i=g(x)_i$. This is the other alternative in the coordinate-covering condition.

## Depends on

- [Separated palette families](separated-palette-families.md)
- [Coordinate-covering pairs](coordinate-covering-pairs.md)
- [Palette stage parameters](palette-stage-parameters.md)

## Sources

- [Claimed statement: `recursivePaletteColouring`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1355-L1370)
