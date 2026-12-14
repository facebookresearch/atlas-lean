# A short Theta path for an incoming Yao–Yao edge from the third or fifth cone

Let $P$ be a finite set of distinct points in the plane and let $m\ge2$. Let $\alpha=\pi/(3m)$ and use the $6m$ cones of angle $\alpha$ of the [Yao graph](../directed-yao-graph.md) $Y_{6m}(P)$ and its [pruned graph](../incoming-pruning-in-a-yao-yao-graph.md) $YY_{6m}(P)$, with the same positive horizontal start ray as $\Theta_6(P)$ and cones that include their clockwise bounding ray. For distinct $a,b\in P$, $C_Y(a,b)$ is the cone of angle $\alpha$ with apex $a$ that contains $b$. Let $a,a',b'\in P$ be distinct, with the arc $a\to b'$ of $Y_{6m}(P)$ in $C_{\Theta1}(a)$, and the arc $a'\to b'$ of $YY_{6m}(P)$ with $a'\in C_Y(b',a)$, and with $a'\in C_{\Theta3}(a)\cup C_{\Theta5}(a)$. Then there is a path in $\Theta_6(P)$ from $a$ to $a'$ of length less than $\dfrac{4}{\sqrt3}\,|a'b'|\sin\alpha$.

## Depends on

- [The six-cone Theta graph](../six-cone-theta-graph.md)
- [Directed Yao graphs on planar points](../directed-yao-graph.md)
- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md), for the arc $a'\to b'$ kept by $b'$.

## Proof depends on

- The stretch bound $2$ for the six-cone Theta graph with ties broken, for every finite point set, which Bauer and Damian quote from Bonichon et al. as their Theorem 1, for a path from $a$ to $a'$ of length at most $2|aa'|$.

## Expansion

A good expansion adds a page stating the stretch bound $2$ for the six-cone Theta graph with ties broken, for every finite point set, on a settling source.

## Status

As of 14 December 2026, Bonichon, Gavoille, Hanusse and Ilcinkas (WG 2010, LNCS 6410, pp. 266–278, and the HAL report hal-00454565v1) state the stretch bound $2$ only for non-degenerate point sets and for the graph with every closest arc (issue #43915); for the graph with ties broken and every finite point set the bound is known only as Bauer and Damian (SODA 2013, read as arXiv:1206.3628v1) quote it as their Theorem 1. The related bound for non-degenerate point sets, with closed cones and every closest arc, is on the page [The six-cone Theta graph with every closest arc is a 2-spanner for non-degenerate point sets](../six-cone-theta-stretch-factor.md); it is not the bound used here, because the graph there has ties broken and half-open cones, and a path in the every-closest-arc graph with closed cones need not lie in it.

## Sources

- M. Bauer and M. Damian, *An Infinite Class of Sparse-Yao Spanners*, SODA 2013, pp. 184–196 ([author version, arXiv:1206.3628v1](https://arxiv.org/abs/1206.3628v1), the version read), §2, Lemma 4, and §4, “Proof of Lemma 4”. The source writes $k$ for $m$ and proves the case $a'\in C_{\Theta3}(a)$, with the case $a'\in C_{\Theta5}(a)$ symmetric. It calls the bound not necessarily tight.
- N. Bonichon, C. Gavoille, N. Hanusse and D. Ilcinkas, *Connections between Theta-Graphs, Delaunay Triangulations, and Orthogonal Surfaces*, WG 2010, LNCS 6410, pp. 266–278 ([doi:10.1007/978-3-642-16926-7_25](https://doi.org/10.1007/978-3-642-16926-7_25)) and the [HAL report hal-00454565v1](https://inria.hal.science/hal-00454565/document), for the stretch bound in the status line.
