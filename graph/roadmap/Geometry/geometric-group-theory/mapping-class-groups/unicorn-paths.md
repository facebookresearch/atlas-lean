# Unicorn paths in the arc graph

Let $S$ be a compact connected orientable surface with nonempty boundary $\partial S$, and let $a$ and $b$ be arcs representing distinct vertices of $\mathcal A(S)$. Put them in minimal position: take distinct endpoints and transverse interior intersections, with the least possible number of intersections among representatives of the two classes. Choose an endpoint $\alpha$ of $a$ and an endpoint $\beta$ of $b$. For each intersection $p$, take the subarc $a_p$ from $\alpha$ to $p$ and the subarc $b_p$ from $\beta$ to $p$. Keep $a_p\cup b_p$ exactly when $a_p\cap b_p=\{p\}$. The retained unions are essential arcs. Order them by placing $a_p\cup b_p$ before $a_q\cup b_q$ when $a_q\subsetneq a_p$ and $b_p\subsetneq b_q$. The unicorn path $P(a^\alpha,b^\beta)$ is the sequence of arc vertices given by this ordered list, preceded by the class of $a$ and followed by the class of $b$. Consecutive vertices are adjacent, including when the list is empty and the path is a single edge.

## Depends on

- [The arc-and-curve graph of a surface](arc-and-curve-graph-of-a-surface.md)

## Proof depends on

None.

## Sources

- Sebastian Hensel, Piotr Przytycki, and Richard C. H. Webb, "$1$-slim triangles and uniform hyperbolicity for arc graphs and curve graphs", Journal of the European Mathematical Society 17 (2015), 755–762, doi:10.4171/JEMS/517; arXiv:1301.5577v1, Definition 3.1 and Remark 3.2.
