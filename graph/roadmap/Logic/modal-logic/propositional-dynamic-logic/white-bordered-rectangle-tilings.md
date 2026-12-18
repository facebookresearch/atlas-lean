# White-bordered rectangle tiling systems

A domino tiling system consists of a finite set $S$ of colors, a distinguished white color $w\in S$, and a set of tiles $T\subseteq S^4$. The coordinates of a tile are its left, bottom, right, and top edge colors, in that order. For positive integers $n,m$, a white-bordered tiling of the $n$ by $m$ rectangle is a map from $\{0,\ldots,n-1\}\times\{0,\ldots,m-1\}$ to $T$. At each position $(i,j)$, the left, bottom, right, and top colors are white exactly when $i=0$, $j=0$, $i=n-1$, and $j=m-1$, respectively. For every $0\le i<n-1$ and $0\le j<m$, the right color at $(i,j)$ equals the left color at $(i+1,j)$. For every $0\le i<n$ and $0\le j<m-1$, the top color at $(i,j)$ equals the bottom color at $(i,j+1)$. The system is solvable if such a tiling exists for some positive $n,m$.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Bednarczyk, "Exploring non-regular extensions of propositional dynamic logic with description-logics features", Logical Methods in Computer Science 20(2), paper 7 (2024), doi:10.46298/lmcs-20(2:7)2024, arXiv:2307.09913v5, Section 4, definition before Example 4.1 and solvability after that example, pp. 7:9–7:10.
