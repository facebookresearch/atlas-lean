# Synthesis for six-player Petri games with local safety is undecidable

The synthesis problem for $6$-player [Petri games](petri-games-and-winning-strategies.md) is [undecidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), already for games with a local safety condition in which every reachable marking has at most three system players: no algorithm decides, given such a Petri game, whether it has a winning strategy.

## Remarks

The source's claims beyond the statement above. Undecidability already holds with two system players, in games with two additional environment players (§4, p. 129). For comparison, [synthesis is decidable for Petri games with at most four players and a global safety condition](synthesis-for-petri-games-with-at-most-four-players-is-decidable.md), and the source leaves the case of five players open (§5, p. 129).

## Depends on

- [Petri games and winning strategies](petri-games-and-winning-strategies.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The ω bipartite coloring problem reduces to synthesis for six-player Petri games](omega-bipartite-coloring-reduces-to-six-player-petri-games.md)
- [Undecidability of the ω bipartite coloring problem](omega-bipartite-coloring-problem-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, read as arXiv:2310.01000v1, the proceedings version: the abstract and the introduction (pp. 115–116); Theorem 4.1 and the remarks after its proof (§4, pp. 128–129); the conclusions (§5, p. 129). <https://arxiv.org/abs/2310.01000v1>
