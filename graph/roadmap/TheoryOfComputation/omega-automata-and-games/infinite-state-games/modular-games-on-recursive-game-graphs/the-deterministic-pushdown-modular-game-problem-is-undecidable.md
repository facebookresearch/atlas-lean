# Modular games with deterministic pushdown winning conditions are undecidable

The pushdown modular game problem on [recursive game graphs](modular-games-on-recursive-game-graphs.md) is [undecidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), even for winning conditions defined by deterministic [pushdown automata](../../../automata-and-formal-languages/context-free-grammars-and-parsing/pushdown-automata/pda.md): no algorithm decides, given a recursive game graph $G$ and a deterministic pushdown automaton $P$, whether some modular strategy of player 0 is winning in the pushdown modular game $\langle G, P \rangle$. Plays, words and winning are read as in [the reduction from intersection nonemptiness](modular-strategy-criterion-for-the-two-tagged-calls.md): plays may be finite, ending at a vertex with no moves, where no move is required; the word of such a play is the finite word of its labels; $P$ accepts finite words by final state; and a modular strategy of player 0 is winning when every play that conforms to it ends at a vertex with no moves with a word that $P$ accepts.

## Remarks

The source's claims beyond the statement above. The source traces the undecidability to the stack of the specification automaton, which moves independently of the calls and returns made in the game graph (§3, p. 264). For winning conditions given by visibly pushdown automata, whose stack follows the calls and returns, the problem is decidable (§4, pp. 265–267; see [modular games with nondeterministic visibly pushdown winning conditions are decidable in doubly exponential time](nondeterministic-vpa-modular-games-in-2exptime.md)).

## Depends on

- [Modular games on recursive game graphs](modular-games-on-recursive-game-graphs.md)
- [Pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/pushdown-automata/pda.md)
- [Deterministic pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Tagged sum of two final-state pushdown automata](tagged-sum-of-two-final-state-pushdown-automata.md)
- [Modular strategy criterion for the two tagged calls](modular-strategy-criterion-for-the-two-tagged-calls.md)
- [Intersection emptiness and inclusion for real-time one-turn deterministic pushdown automata are undecidable](intersection-emptiness-of-real-time-one-turn-dpda-languages-is-undecidable.md)

## Sources

- I. De Crescenzo, S. La Torre and Y. Velner, *Visibly pushdown modular games*, in *GandALF 2014*, Electronic Proceedings in Theoretical Computer Science 161, pp. 260–274, 2014, doi:10.4204/EPTCS.161.22, read as arXiv:1408.5969v1, the proceedings version: Theorem 1 with the reduction before it (§3, pp. 264–265); the decidable case (§4, pp. 265–267). <https://arxiv.org/abs/1408.5969v1>
- H. Fernau, P. Wolf and T. Yamakami, *Synchronizing deterministic push-down automata can be really hard*, 45th International Symposium on Mathematical Foundations of Computer Science (MFCS 2020), LIPIcs 170, article 33, doi:10.4230/LIPIcs.MFCS.2020.33: Theorem 11 (§5, p. 33:8), for the undecidability of intersection emptiness. <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2020.33>
