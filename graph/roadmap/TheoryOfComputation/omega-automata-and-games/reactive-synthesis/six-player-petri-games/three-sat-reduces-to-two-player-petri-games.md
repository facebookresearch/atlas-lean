# 3-SAT reduces to synthesis for two-player Petri games

Satisfiability of formulas in conjunctive normal form with three literals per clause reduces in polynomial time to synthesis for two-player Petri games, even without environment players.

**Theorem.** There is a map, computable in polynomial time, that sends every propositional formula in conjunctive normal form whose clauses each consist of exactly three literals, not necessarily distinct, to a $2$-player [Petri game](petri-games-and-winning-strategies.md) without environment places, such that the Petri game has a winning strategy if and only if the formula is satisfiable.

## Depends on

- [Petri games and winning strategies](petri-games-and-winning-strategies.md)
- [Polynomial-time computable functions](../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Proof depends on

None.

## Sources

- P. Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, pp. 115–131, doi:10.4204/EPTCS.390.8, read as arXiv:2310.01000v1, the proceedings version: Lemma 3.1 with its proof and Figure 4, and the remark after it that the two-player case needs no environment player (§3, pp. 120–121). <https://arxiv.org/abs/2310.01000v1>
