# Stable edges and excluded patterns give finite separators

Let $\mathcal C$ be a pattern-free class of simple undirected graphs in which
adjacency is stable. For every $r\in\mathbb N$, every graph $M$ satisfying all
first-order graph sentences true throughout $\mathcal C$ is $r$-separable.
Thus in any elementary extension of $M$, each new vertex can be separated from
all of $M$ at radius $r$ by one flip over a finite set of vertices of $M$.

## Depends on

- [Pattern-free graph classes](pattern-free-classes.md)
- [Stable, dependent, monadically stable and monadically dependent classes](../monadically-stable-and-monadically-dependent-classes.md)
- [Separability in elementary graph extensions](separability-in-elementary-extensions.md)

## Proof depends on

None.

## Expansion

Separate the transfer of the two exclusions to the elementary closure from
Theorem 7.1 for a single graph. For the induction on radius, isolate the finite
neighborhood types in a ball disjoint from the base graph (Lemma 7.10), the
one-step separator that preserves the inner ball (Lemma 7.3) and the behavior
of elementary extensions and both exclusions under the flips used in §7.3.

## Sources

- Gajarský et al., [*Flipper games for monadically stable graph classes*](https://arxiv.org/pdf/2301.13735v2), full version, Theorem 1.4(3)–(4), p. 6, and §7, Theorem 7.1 and Corollary 7.2, p. 31, with §7.3, p. 35.
- Gajarský et al., [*Flipper Games for Monadically Stable Graph Classes*](https://doi.org/10.4230/LIPIcs.ICALP.2023.128), ICALP 2023, Theorem 5, (3) to (4), p. 128:5, and §3, Figure 2, p. 128:9.
