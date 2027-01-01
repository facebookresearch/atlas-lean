# The domino problem at Wang tile parameter at most one is decidable

A finite Wang tile set of color deficiency at most one tiles the plane if and only if it admits a periodic tiling; consequently its domino problem is decidable.

**Theorem.** Let $T$ be a finite set of [Wang tiles](wang-tiles-and-valid-tilings.md) with [color deficiency](color-deficiency-of-a-wang-tile-set.md) $\delta(T)\le1$. Then $T$ admits a valid tiling of $\mathbb Z^2$ if and only if it admits a valid doubly periodic tiling. There is therefore an algorithm that decides, for every such $T$, whether it tiles the plane.

## Depends on

- [Color deficiency of a Wang tile set](color-deficiency-of-a-wang-tile-set.md)

## Proof depends on

- [Wang bars and the tiling problem for k Wang bars](wang-bars-and-the-tiling-problem-for-k-wang-bars.md)
- [Compactness criterion for Wang tilings](exists-valid-iff-squares.md)

## Expansion

The proof is not a single elementary step. A complete expansion needs pages for the source's Lemma 1.1 and Propositions 2.1–2.2, the reverse reduction from tile sets of parameter at most $k$ to at most $2k$ Wang bars in Theorem 2.2, and the chain of geometric lemmas proving in Section 4 that every tiling by two Wang bars can be replaced by a periodic one.

## Sources

- E. Jeandel and N. Rolin, "Fixed Parameter Undecidability for Wang Tilesets", in E. Formenti (ed.), *Proceedings AUTOMATA and JAC 2012*, Electronic Proceedings in Theoretical Computer Science 90, 2012, pp. 69–85, doi:[10.4204/EPTCS.90.6](https://doi.org/10.4204/EPTCS.90.6); Theorem 1.1 on p. 72, Lemma 1.1 on p. 71, Theorem 2.2 and its prerequisites on pp. 74–79, and Theorem 4.1 with its proof on pp. 83–85 (numbering of arXiv:1208.2769v1).
