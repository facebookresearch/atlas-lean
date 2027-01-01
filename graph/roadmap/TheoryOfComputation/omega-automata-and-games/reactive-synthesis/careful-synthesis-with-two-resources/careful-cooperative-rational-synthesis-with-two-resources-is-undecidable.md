# Careful cooperative rational synthesis with two resources is undecidable

The [careful cooperative rational synthesis](../careful-cooperative-rational-synthesis-with-comm.md) problem is undecidable, even when restricted to two-player games over two resources in which Player 1's objective and the global specification are reachability objectives $\Diamond p$ for an atomic proposition $p$ and Player 2's objective is a disjunction $\Diamond p \vee \Diamond q$ of two of them: no algorithm decides, given such a game with its cost function into $\mathbb Z^2$, encoded in binary, and its objectives, whether careful cooperative rational synthesis has a solution.

The page assumes that games, cost functions and [formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md) are coded by natural numbers through a Gödel numbering that is computable in both directions, and that an input is coded by the tuple of the codes under a computable tupling of natural numbers; a problem is *undecidable* when its set of codes of positive instances is not [decidable by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. With a single common resource, the existence of such an equilibrium can be decided in polynomial space for parity objectives and in doubly exponential space for LTL objectives, as the source recalls from earlier work of four of its authors (introduction, p. 4). When every resource $i$ has a capacity $B_i$, so that an increase beyond $B_i$ is lost, the problem with LTL objectives lies in 2EXPTIME (Section 4, Proposition 6 and the paragraph before Theorem 7, p. 12); Theorem 7 also states 2EXPTIME-hardness, which the source does not prove.

## Depends on

- [Careful cooperative rational synthesis with common resources](../careful-cooperative-rational-synthesis-with-comm.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [The eventually operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/eventually.md)
- [Disjunction in LTL](../../../../Logic/temporal-logic/linear-temporal-logic/or.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reachability in two-counter automata with guards is undecidable](../../../equivalence-of-models/counter-machines/reachability-in-two-counter-automata-with-guards-is-undecidable.md)
- [A two-counter automaton reaches its target with zero counters exactly when its careful synthesis game has a solution](two-counter-reachability-iff-careful-synthesis-solution.md)
- [The careful synthesis game of a two-counter automaton](careful-synthesis-game-of-a-two-counter-automaton.md), computed from $(\Gamma, t)$ by its explicit construction
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj and N. Troquard, "Careful autonomous agents in environments with multiple common resources", in *Proceedings of the Second Workshop on Agents and Robots for reliable Engineered Autonomy (AREA 2022)*, Electronic Proceedings in Theoretical Computer Science 362, pp. 3–14, 2022, doi:10.4204/EPTCS.362.3; read as arXiv:2207.09707v1, the proceedings' typeset version with its page numbers: Theorem 5 in Section 3 (p. 10), which calls all three objectives reachability objectives; the introduction (p. 4); and Section 4 with Proposition 6 and Theorem 7 (pp. 11–12).
