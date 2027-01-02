# The next point of a snake embedding is new

Let $\mathfrak A$, $(N,M)$, $\mathfrak f$, $a=\mathfrak f(N,M)$ and $b$ be as in [the lemma on the labels and edges of the next point](labels-and-edges-of-the-next-snake-point.md). So $P^{\mathfrak A}$ is transitive, $\mathfrak A$ is a model of [the snake axiomatization](snake-axiomatization.md), $\mathfrak f$ is a homomorphism from the initial segment $\mathfrak S_{(N,M)}$ of the [infinite snake](snake-structures.md) that preserves satisfaction and dissatisfaction of $B,T_0,T_1,T_2,E$, and $P(a,b)$ holds together with $H(a,b)$, if $(N,M)$ is a final pair, and with $V(a,b)$ otherwise.

Then $b\ne\mathfrak f(n,m)$ for all $(n,m)\in\mathbb S_{(N,M)}$.

The axioms do not say that $P$ is irreflexive, so $P(a,b)$ alone does not exclude that $b$ is one of the earlier points.

## Depends on

- [The next point of a snake embedding has the right labels and edges](labels-and-edges-of-the-next-snake-point.md)
- [Snake structures](snake-structures.md)
- [The snake axiomatization and grid-closing query](snake-axiomatization.md)

## Proof depends on

- [Horizontal edges along vertical chains in models of the snake axiomatization](horizontal-edges-along-vertical-chains.md)

## Expansion

If $b$ is an earlier point, horizontal edges between columns that are not adjacent follow. The proof moves such an edge up and down along the columns, until the labels at the top or at the bottom of a column give a contradiction. No further steps need pages.

## Sources

- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards", in *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, 2025, pp. 89–99, [doi:10.24963/kr.2025/9](https://doi.org/10.24963/kr.2025/9), Section 5, Lemma 5.2, p. 97: background, for the one-step extension of a snake embedding.

The statement and its proof are derived here.
