# A short Theta path for an incoming Yao–Yao edge from the sixth cone

Let $P$ be a finite set of distinct points in the plane and let $m\ge3$. Let $\alpha=\pi/(3m)$ and use the $6m$ cones of angle $\alpha$ of the [Yao graph](../directed-yao-graph.md) $Y_{6m}(P)$ and its [pruned graph](../incoming-pruning-in-a-yao-yao-graph.md) $YY_{6m}(P)$, with the same positive horizontal start ray as $\Theta_6(P)$ and cones that include their clockwise bounding ray. For distinct $a,b\in P$, $C_Y(a,b)$ is the cone of angle $\alpha$ with apex $a$ that contains $b$. Let $a,b,a',b'\in P$ be distinct, with the arc $a\to b$ of $\Theta_6(P)$ in $C_{\Theta1}(a)$ below the bisector of $C_{\Theta1}(a)$, the arc $a\to b'$ of $Y_{6m}(P)$ with $b'\in C_Y(a,b)$, the arc $a'\to b'$ of $YY_{6m}(P)$ with $a'\in C_Y(b',a)$ and with $a'\in C_{\Theta6}(a)$. Let $h$ be the foot of the perpendicular from $a'$ to the line $ab$. Then there is a path in $\Theta_6(P)$ from $a'$ to $a$ of length less than $|ah|+\left(1+\dfrac{2}{\sqrt3}\right)|a'h|$, each of whose edges is strictly shorter than $|ab|$.

## Depends on

- [The six-cone Theta graph](../six-cone-theta-graph.md)
- [Directed Yao graphs on planar points](../directed-yao-graph.md)
- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md)

## Proof depends on

- [A short Theta path through the trapezoid of an empty triangle](theta-path-in-the-trapezoid-of-an-empty-triangle.md), for the path from $a'$ to $a$ across the trapezoid below $T(a,b)$ and for the bound on its edges.

## Sources

- M. Bauer and M. Damian, *An Infinite Class of Sparse-Yao Spanners*, SODA 2013, pp. 184–196 ([author version, arXiv:1206.3628v1](https://arxiv.org/abs/1206.3628v1), the version read), §2, Lemma 6, and §4, “Proof of Lemma 6”. The source writes $k$ for $m$ and states the lemma for $k>2$. Its hypothesis (iii) also places the sender $a'$ lower than the line $ab'$; the page omits this clause, which follows from the other hypotheses: $b'\in C_Y(a,b)\subset C_{\Theta1}(a)$, because the $6m$ Yao cones refine the six Theta cones, and every point of $C_{\Theta6}(a)$ other than $a$ lies below the line $ab'$ when $b'\in C_{\Theta1}(a)$. The source states the lemma for an edge strictly below the bisector, while its proof of Theorem 7 (§3, p. 6) also applies it to an edge that lies on the bisector; the statement here is the source's, so the case of an edge along the bisector is recorded on the page of Theorem 7 as not covered.
