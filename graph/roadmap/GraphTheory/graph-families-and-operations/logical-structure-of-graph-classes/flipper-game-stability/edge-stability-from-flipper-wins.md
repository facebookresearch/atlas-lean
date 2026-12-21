# Bounded Flipper wins force a stable edge relation

Suppose that for each radius $r\in\mathbb N$ there is a round bound $k$
within which Flipper can win the shrinking game with atomic flips on every
nonempty member of a class $\mathcal C$ of simple undirected graphs.

Then adjacency is stable in $\mathcal C$: there is a positive integer $n$ such
that no member has vertices $a_1,\ldots,a_n,b_1,\ldots,b_n$ with $a_i$ adjacent
to $b_j$ exactly when $i<j$. In particular this excludes a semi-induced
half-graph of order $n$, where all $2n$ vertices are distinct and edges within
each side are unrestricted.

## Depends on

- [The Flipper game at fixed radius](radius-flipper-game.md)
- [Stable, dependent, monadically stable and monadically dependent classes](../monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [Existential ladders give Localizer arbitrarily long plays](existential-ladders-and-long-plays.md)

## Sources

- Gajarský et al., [*Flipper games for monadically stable graph classes*](https://arxiv.org/pdf/2301.13735v2), full version, §2.1, pp. 9–10, and §4.2, Lemma 4.5 and its application to Theorem 1.4(2), p. 19.
- Gajarský et al., [*Flipper Games for Monadically Stable Graph Classes*](https://doi.org/10.4230/LIPIcs.ICALP.2023.128), ICALP 2023, Theorem 5, (6) to (2), pp. 128:5–6, and §2, p. 128:7.
