# Kauffman smoothing states of a link diagram

A Kauffman state assigns a binary choice of $0$-smoothing or $1$-smoothing to each crossing of a planar link diagram, replacing the diagram by a disjoint union of embedded planar circles.

Let $D$ be a link diagram with ordered crossing set $V(D) = \{v_1, \dots, v_c\}$ ($c = c(D) \ge 0$). At a crossing $v$ whose four incident darts in counterclockwise order are $(d_0, d_1, d_2, d_3)$ with $(d_0, d_2)$ the over-strand and $(d_1, d_3)$ the under-strand:

- the *$0$-smoothing* (or *$A$-smoothing*) opens the two planar regions swept out by rotating the over-strand counterclockwise toward the under-strand, pairing $\{d_0, d_3\}$ and $\{d_1, d_2\}$;
- the *$1$-smoothing* (or *$B$-smoothing*) opens the complementary regions swept out clockwise, pairing $\{d_0, d_1\}$ and $\{d_2, d_3\}$.

A *Kauffman smoothing state* is a tuple $\alpha = (\alpha_1, \dots, \alpha_c) \in \{0, 1\}^c$. Applying the $\alpha_r$-smoothing at each crossing $v_r$ yields a crossingless planar diagram $D_\alpha$ consisting of $k(\alpha) \ge 0$ disjoint simple closed curves (counting any isolated crossingless components of $D$; for a nonempty link diagram, $k(\alpha) \ge 1$). The *Hamming weight* of $\alpha$ is $|\alpha| = \sum_{r=1}^c \alpha_r \in \{0, \dots, c\}$, and the number of $0$-smoothings is $c - |\alpha|$.

For an oriented crossing $v$, the *oriented smoothing* (preserving strand orientations) is the $0$-smoothing when $\varepsilon(v) = +1$ and the $1$-smoothing when $\varepsilon(v) = -1$. Accordingly, the unique *oriented state* $\alpha_{\mathrm{or}}(D)$ satisfies $|\alpha_{\mathrm{or}}(D)| = n_-(D)$, and its circles are the *Seifert circles* of $D$.

## Depends on

- [Dart diagram](../knot-diagrams/dart-diagram.md)
- [Number of components of a dart diagram](../knot-diagrams/component-count.md)
- [Oriented link diagram, crossing sign, and writhe](oriented-link-diagram-and-crossing-sign.md)

## Proof depends on

None.

## Sources

- L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), no. 3, 395-407, Section 2, [doi:10.1016/0040-9383(87)90009-7](https://doi.org/10.1016/0040-9383(87)90009-7).
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Section 2, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
