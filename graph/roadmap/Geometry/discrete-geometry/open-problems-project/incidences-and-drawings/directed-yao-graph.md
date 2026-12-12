# Directed Yao graphs on planar points

Fix a positive integer $k$ and a finite set $P$ of distinct points in the Euclidean plane. Use the same polar axis at every point. At each $u\in P$, divide the directions around $u$ into $k$ sectors of angle $2\pi/k$. Use half-open intervals so that each direction belongs to exactly one sector. For each sector containing a point of $P\setminus\{u\}$, choose a point $v$ of least Euclidean distance from $u$ and put the arc $u\to v$ in $Y_k(P)$. Break distance ties by a fixed consistent rule. An empty sector contributes no arc.

Two boundary conventions occur in the literature: include the starting ray and exclude the ending ray, or exclude the starting ray and include the ending ray. A construction uses one convention throughout and a theorem about it specifies the convention it takes. The minimizing distance is $\|u-v\|$, not the distance to the projection of $v$ on a sector bisector.

*Formalization note.* The Lean declaration takes $P$ as a finite set of complex numbers with the Euclidean norm and makes the shared choices explicit parameters: the polar axis is a fixed angle; the boundary convention is a Boolean, with sector $j$ equal to $[j\,2\pi/k,(j+1)\,2\pi/k)$ for angles reduced to $[0,2\pi)$ when it is true and $(j\,2\pi/k,(j+1)\,2\pi/k]$ for angles reduced to $(0,2\pi]$ when it is false; and the tie-breaking rule is an injective ranking $r:P\to\mathbb N$, keeping the point of smallest rank among the distance minimizers. It characterizes the arc set of $Y_k(P)$ for those parameters.

## Expansion

Statement prerequisites:

Euclidean distance, translated angular sectors with a fixed polar axis, and directed graphs.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §1, pp. 62:1–62:2 (left-closed sectors and consistent ties).
- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, Definition 2 and the comparison with $\Theta$-graphs in §1 (right-closed sectors and Euclidean distance).
