# The ω bipartite coloring problem reduces to synthesis for six-player Petri games

There is a [computable](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) map that sends every input $CP$ of the [$\omega$ bipartite coloring problem](omega-bipartite-coloring-problem.md), with colors $C$ and constraint $(C_i, DP, HP, VP)$, to a $6$-player [Petri game](petri-games-and-winning-strategies.md) $G_{CP}$ whose winning condition is a global safety condition, in which every reachable marking has at most three system players, such that $G_{CP}$ has a winning strategy if and only if $CP$ has a solution.

## Depends on

- [Petri games and winning strategies](petri-games-and-winning-strategies.md)
- [The ω bipartite coloring problem](omega-bipartite-coloring-problem.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, read as arXiv:2310.01000v1, the proceedings version: the compared rounds of two players, Definition 4.2 and Figure 8 (§4, pp. 126–127); the number of rounds, Theorem 4.1 and its proof, Figure 9 and the remark after it (§4, pp. 128–129). <https://arxiv.org/abs/2310.01000v1>
