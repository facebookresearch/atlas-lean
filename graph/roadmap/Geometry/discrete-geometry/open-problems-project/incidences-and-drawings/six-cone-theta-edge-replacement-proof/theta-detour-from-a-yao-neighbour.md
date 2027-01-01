# A Theta detour from a Yao neighbour to the Theta neighbour

Let $P$ be a finite set of distinct points in the plane and let $m\ge2$. Let $\alpha=\pi/(3m)$ and use the $6m$ cones of angle $\alpha$ of the [Yao graph](../directed-yao-graph.md) $Y_{6m}(P)$, with the same positive horizontal start ray as $\Theta_6(P)$ and cones that include their clockwise bounding ray. For distinct $a,b\in P$, $C_Y(a,b)$ is the cone of angle $\alpha$ with apex $a$ that contains $b$. Let $a,b,b'\in P$ be distinct, with the arc $a\to b$ of $\Theta_6(P)$ in $C_{\Theta1}(a)$ below the bisector of $C_{\Theta1}(a)$, and the arc $a\to b'$ in $Y_{6m}(P)$ with $b'\in C_Y(a,b)$. Let $e$ be the foot of the perpendicular from $b'$ to the line $ab$. Then there is a path in $\Theta_6(P)$ from $b'$ to $b$ of length less than $\sqrt3\,|b'e|$, each of whose edges is strictly shorter than $|ab|$.

## Depends on

- [The six-cone Theta graph](../six-cone-theta-graph.md)
- [Directed Yao graphs on planar points](../directed-yao-graph.md), with $6m$ cones and the clockwise bounding ray included.

## Proof depends on

- [A short Theta path through the trapezoid of an empty triangle](theta-path-in-the-trapezoid-of-an-empty-triangle.md), for the path across the trapezoid below $T(a,b)$ and for the bound on its edges.

## Sources

- M. Bauer and M. Damian, *An Infinite Class of Sparse-Yao Spanners*, SODA 2013, pp. 184–196 ([author version, arXiv:1206.3628v1](https://arxiv.org/abs/1206.3628v1), the version read), §2, Lemma 3, and §4, “Proof of Lemma 3”. The source writes $k$ for $m$. The source states the lemma for an edge strictly below the bisector, while its proof of Theorem 7 (§3, p. 6) also applies it to an edge that lies on the bisector; the statement here is the source's, so the case of an edge along the bisector is recorded on the page of Theorem 7 as not covered.
