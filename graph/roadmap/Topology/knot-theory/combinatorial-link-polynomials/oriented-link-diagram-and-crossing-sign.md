# Oriented link diagram, crossing sign, and writhe

An oriented link diagram equips a regular planar projection of a smooth oriented link with over/under crossing data and strand orientations, assigning each crossing a sign in $\{+1, -1\}$ and the diagram an integer writhe.

Let $L = (\gamma_0, \dots, \gamma_{n-1})$ be an oriented $n$-component smooth link in $\mathbb{R}^3$ whose standard projection $\pi : \mathbb{R}^3 \to \mathbb{R}^2$ is regular, with finite crossing set $V(D)$ of cardinality $c(D) = |V(D)|$. At each crossing $v \in V(D)$, let $\mathbf{u}_v, \mathbf{w}_v \in \mathbb{R}^2$ be the projected tangent vectors of the oriented over-strand and oriented under-strand at $v$, respectively (linearly independent by regularity). The *crossing sign* $\varepsilon(v) \in \{+1, -1\}$ is defined by the right-hand orientation rule:

$$
\varepsilon(v) = \operatorname{sgn}\det(\mathbf{u}_v, \mathbf{w}_v).
$$

Equivalently, in local coordinates where the over-strand is oriented from southwest to northeast, a crossing is *positive* ($\varepsilon(v) = +1$) when the under-strand passes from southeast to northwest, and *negative* ($\varepsilon(v) = -1$) when the under-strand passes from northwest to southeast. Let $n_+(D) = |\{v \in V(D) : \varepsilon(v) = +1\}|$ and $n_-(D) = |\{v \in V(D) : \varepsilon(v) = -1\}|$, so $n_+(D) + n_-(D) = c(D)$. The *writhe* (or *algebraic crossing number*) of $D$ is the integer

$$
w(D) = \sum_{v \in V(D)} \varepsilon(v) = n_+(D) - n_-(D).
$$

For a crossingless diagram ($c(D) = 0$), both $n_+(D)$ and $n_-(D)$ are $0$ and $w(D) = 0$. Combinatorially, an oriented link diagram is represented as a planar dart diagram with an orientation assigned to each strand cycle, where reversing the orientation of every component preserves every crossing sign and hence preserves $w(D)$, whereas reflecting the diagram through the projection plane (reversing all over/under markings) negates every crossing sign and sends $(n_+, n_-, w) \mapsto (n_-, n_+, -w)$.

## Depends on

- [Dart diagram](../knot-diagrams/dart-diagram.md)
- [Number of crossings of a dart diagram](../knot-diagrams/crossing-count.md)
- [Regular projections](../knot-diagrams/is-regular-projection.md)
- [Parametrized link](../knots-links-and-ambient-isotopy/parametrized-link.md)

## Proof depends on

None.

## Sources

- W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics 175, Springer (1997), Chapter 1, pp. 1-10, [doi:10.1007/978-1-4612-0691-0](https://doi.org/10.1007/978-1-4612-0691-0).
- L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), no. 3, 395-407, Section 2, [doi:10.1016/0040-9383(87)90009-7](https://doi.org/10.1016/0040-9383(87)90009-7).
