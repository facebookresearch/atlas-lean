# A short Theta path through the trapezoid of an empty triangle

Let $P$ be a finite set of distinct points in the plane, and let $a,b\in P$ be distinct. Let $x$ and $z$ be the vertices of the triangle $T(a,b)$ other than $a$, and let $y$ be the intersection of the segment $az$ with the line through $b$ parallel to $ax$. (If $b=z$ then $y=b$; if $b=x$ then $y=a$.) If no point of $P$ lies in the closed triangle $byz$ outside the segment $by$, then there is a path in the [six-cone Theta graph](../six-cone-theta-graph.md) $\Theta_6(P)$ from $a$ to $b$ of length at most $|ax|+|ay|$, each of whose edges has length at most $|ax|$. The statement holds for either choice of which of the two other vertices of $T(a,b)$ is called $x$.

## Depends on

- [The six-cone Theta graph](../six-cone-theta-graph.md), with its triangles $T(a,b)$.

## Proof depends on

The proof is by induction on the distance between the two points, with the closest pair as the base case, and splits by the position of the Theta neighbour of $a$ in the cone of $b$ relative to the trapezoid $axby$ of the triangle.

## Sources

- M. Bauer and M. Damian, *An Infinite Class of Sparse-Yao Spanners*, SODA 2013, pp. 184–196 ([author version, arXiv:1206.3628v1](https://arxiv.org/abs/1206.3628v1), the version read), §2, Lemma 2, and §4, “Proof of Lemma 2”. The source states the second claim for a shortest path in $\Theta_6(P)$ from $a$ to $b$; its proof constructs a path with both properties, which is the path the later lemmas use. The source asks that no point of $P$ lie in $\triangle byz$; this is read here as excluding the points off the base $by$, since $b$ itself belongs to $P$ and the source's proof uses points of $P$ on the segment $by$.
