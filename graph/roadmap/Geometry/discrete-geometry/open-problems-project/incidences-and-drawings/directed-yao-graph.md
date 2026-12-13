# Directed Yao graphs on planar points

Fix a positive integer $k$ and a finite set $P$ of distinct points in the Euclidean plane, represented by complex numbers with their Euclidean norm. Use the same polar axis, of fixed angle $\alpha$, at every point. At each $u\in P$, divide the directions around $u$ into $k$ sectors of angle $2\pi/k$. Use half-open intervals so that each direction belongs to exactly one sector. Relative to $\alpha$, sector $j$, for $0\le j<k$, is $[j\,2\pi/k,(j+1)\,2\pi/k)$ with angles reduced to $[0,2\pi)$, or $(j\,2\pi/k,(j+1)\,2\pi/k]$ with angles reduced to $(0,2\pi]$, according to the chosen convention. For each sector containing a point of $P\setminus\{u\}$, choose a point $v$ of least Euclidean distance from $u$ and put the arc $u\to v$ in $Y_k(P)$. Break distance ties by a fixed consistent rule: fix an injective ranking $r:P\to\mathbb N$ and select the point of smallest rank among the distance minimizers. An empty sector contributes no arc.

Two boundary conventions occur in the literature: include the starting ray and exclude the ending ray, or exclude the starting ray and include the ending ray. A construction uses one convention throughout, supplied as a fixed Boolean parameter: true for starting-ray inclusion and false for ending-ray inclusion. The minimizing distance is $\|u-v\|$, not the distance to the projection of $v$ on a sector bisector.

## Expansion

Statement prerequisites:

Euclidean distance, translated angular sectors with a fixed polar axis, and directed graphs.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §1, pp. 62:1–62:2 (left-closed sectors and consistent ties).
- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, Definition 2 and the comparison with $\Theta$-graphs in §1 (right-closed sectors and Euclidean distance).
