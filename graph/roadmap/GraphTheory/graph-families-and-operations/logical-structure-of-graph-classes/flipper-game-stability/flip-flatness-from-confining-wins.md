# Bounded confining wins imply flip-flatness

Let $\mathcal C$ be a class of simple undirected graphs. Suppose for every
$r\in\mathbb N$ there is a bound $k\in\mathbb N$ within which Flipper can win
the radius-$r$ confining game with quantifier-free definable separation on
every nonempty member of $\mathcal C$.

Then $\mathcal C$ is flip-flat. For each $s\in\mathbb N$ some $t\in\mathbb N$
suffices for all $m\in\mathbb N$: there is a threshold $N$ such that every set
of at least $N$ vertices in any member contains $m$ vertices pairwise at
distance greater than $s$ after at most $t$ atomic flips of the whole graph.
Disconnected pairs have infinite distance.

## Depends on

- [The confining game with quantifier-free definable separation](confining-game-with-definable-separation.md)
- [Flip-flat graph classes](flip-flatness.md)

## Proof depends on

- [Finite Ramsey theorem for pairs](../../../../Combinatorics/ramsey-theory/structural-ramsey/ramsey-two-uniform.md)
- [Separation by flips over marked vertices](separation-over-marked-vertices.md)

## Sources

- Gajarský et al., [*Flipper games for monadically stable graph classes*](https://arxiv.org/pdf/2301.13735v2), full version, §4.1, Lemma 4.1, Corollary 4.2 and Claim 4.3, pp. 18–19.
- Gajarský et al., [*Flipper Games for Monadically Stable Graph Classes*](https://doi.org/10.4230/LIPIcs.ICALP.2023.128), ICALP 2023, Theorem 5, pp. 128:5–6, and §3, Figure 2 and the discussion of (5) to (7), p. 128:9.
