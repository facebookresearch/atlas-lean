# Emptiness of distributed automata is undecidable, already on directed paths

No algorithm decides whether a given distributed automaton accepts some pointed directed path, and none decides whether it
accepts some pointed graph at all.

**Theorem.** For [distributed automata](distributed-automata.md), the directed-path emptiness problem is undecidable: given
$\mathcal{A}$, it is undecidable whether $\mathcal{A}$ accepts some pointed directed path. The general emptiness problem, whether
$\mathcal{A}$ accepts some pointed graph, is undecidable as well.

## Depends on

- [Distributed automata](distributed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [A distributed automaton that follows a Turing machine along a directed path](distributed-automata-following-a-turing-machine-along-a-path.md)
- [Distributed automata whose graph emptiness agrees with their path emptiness](reducing-graph-emptiness-to-path-emptiness.md)

## Remarks

The source's claims beyond the statement above.

- Emptiness is decidable for *forgetful* distributed automata, in which the next state of a node does not depend on its own current state, and on directed paths forgetful automata are equivalent to finite word automata (Theorem 4 and Proposition 2 of the source).

## Sources

- A. Kuusisto and F. Reiter, "Emptiness problems for distributed automata", *Information and Computation* 272, article 104503, 2020, doi:10.1016/j.ic.2019.104503; conference version in *GandALF 2017*, Electronic Proceedings in Theoretical Computer Science 256, pp. 210–222, 2017, doi:10.4204/EPTCS.256.15. Section 5 of the version arXiv:1705.02609v2: Theorem 5 with its proof sketch, Lemmas 6 and 7 (tree model property and monovisioned automata), and Theorem 4 and Proposition 2 (forgetful automata).
