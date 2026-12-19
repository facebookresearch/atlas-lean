# Tilings of a region of the plane by a finite set of Wang tiles

A finite set of Wang tiles tiles a set of lattice points when the points can be given tiles of the set so that any two tiles at horizontally or vertically adjacent points of the set have the same colour on their common edge.

A [Wang tile](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) is here a quadruple $t = (t_W, t_E, t_N, t_S) \in \mathbb N^4$, read as a unit square whose west, east, north and south edges have the colours $t_W$, $t_E$, $t_N$ and $t_S$. Let $\mathcal W \subseteq \mathbb N^4$ be a finite set of tiles and $D \subseteq \mathbb Z^2$. A *$\mathcal W$-tiling of $D$* is a map $\tau : D \to \mathcal W$, written $\tau(s) = (\tau_W(s), \tau_E(s), \tau_N(s), \tau_S(s))$, such that for all $(m, n) \in \mathbb Z^2$

$$
\tau_E(m, n) = \tau_W(m + 1, n) \ \text{ if } (m, n), (m + 1, n) \in D, \qquad \tau_N(m, n) = \tau_S(m, n + 1) \ \text{ if } (m, n), (m, n + 1) \in D.
$$

The set $\mathcal W$ *tiles* $D$ when there is a $\mathcal W$-tiling of $D$. The empty set $D = \varnothing$ is tiled by every $\mathcal W$, and a nonempty $D$ is tiled by no empty $\mathcal W$.

The page reads the matching condition of the source pair by pair: each equation is required whenever both of its points lie in $D$.

## Remarks

The source's claims beyond the statement above. The source describes a Wang tile as a square with coloured sides whose orientation is fixed, so that tiles may be neither rotated nor reflected (p. 2). The page reads display (1) of Definition 2.11 (p. 8) pair by pair, following the source's verbal gloss of the condition, under which neighbouring tiles agree in colour along their shared side.

## Depends on

- [Wang tiles and valid tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, First View, pp. 1–27, published online 25 November 2026, [doi:10.1017/jsl.2026.10277](https://doi.org/10.1017/jsl.2026.10277); read in the published open-access version, whose page and theorem numbers are used here: Section 1, p. 2 (Wang tiles); Section 2.3, Definition 2.11, p. 8. The latest preprint is [arXiv:2605.29880v2](https://arxiv.org/abs/2605.29880v2).
