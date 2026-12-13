# Directed Yao graphs on planar points

Fix a positive integer $k$ and a finite set $P$ of distinct points in the Euclidean plane $\mathbb C$. Fix a polar-axis angle $\mathrm{axis}\in\mathbb R$, a Boolean $\mathrm{startInclusive}$, and an injective ranking $\mathrm{rank}:P\to\mathbb N$. Use the same polar axis, boundary convention, and ranking at every point. At each $u\in P$, divide the nonzero directions around $u$ into $k$ translated angular sectors of angle $2\pi/k$, measured relative to the fixed polar axis.

For $v\ne u$, reduce $\arg(v-u)-\mathrm{axis}$ modulo $2\pi$. When $\mathrm{startInclusive}=\mathrm{true}$, reduce to $[0,2\pi)$ and use sector intervals $[j\cdot2\pi/k,(j+1)\cdot2\pi/k)$. When $\mathrm{startInclusive}=\mathrm{false}$, reduce to $(0,2\pi]$ and use sector intervals $(j\cdot2\pi/k,(j+1)\cdot2\pi/k]$. In both cases $j\in\{0,\ldots,k-1\}$, and each nonzero direction belongs to exactly one sector.

The directed graph $Y_k(P)$ has vertex set $P$ and no self-arcs. For each sector containing a point of $P\setminus\{u\}$, choose a point $v$ of least Euclidean distance $\|v-u\|$ from $u$, breaking distance ties by the smallest value of the fixed ranking, and put the arc $u\to v$ in $Y_k(P)$. These choices give exactly its arc relation: $u\to v$ is an arc if and only if $u\ne v$ and some sector about $u$ contains $v$ such that every $w\in P\setminus\{u\}$ in that sector satisfies $\|v-u\|\le\|w-u\|$ and, whenever these distances are equal, $\mathrm{rank}(v)\le\mathrm{rank}(w)$. An empty sector contributes no arc.

## Expansion

Statement prerequisites:

Euclidean distance, translated angular sectors with a fixed polar axis, and directed graphs.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §1, pp. 62:1–62:2 (left-closed sectors and consistent ties).
- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, Definition 2 and the comparison with $\Theta$-graphs in §1 (right-closed sectors and Euclidean distance).
