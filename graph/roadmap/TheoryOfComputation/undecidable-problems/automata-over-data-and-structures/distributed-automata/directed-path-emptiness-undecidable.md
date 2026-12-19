# Undecidability of emptiness on directed paths

There is no algorithm that, given the finite tables of a distributed automaton over one edge relation, decides whether it accepts some pointed directed path. The paths are nonempty finite chains $v_0\to\cdots\to v_t$ ($t\geq 0$), with the point at $v_t$. The vertices update synchronously, and the path is accepted if $v_t$ ever enters an accepting state. The reduction already uses unlabeled paths.

## Proof sketch

Kuusisto and Reiter transform a deterministic single-tape machine started on the empty tape into an automaton whose language contains a pointed path exactly when the machine reaches its halting state. A decision procedure for path emptiness would therefore decide this halting question.

## Depends on

- [Distributed automata, directed paths and acceptance](distributed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of single-tape halting on input words](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Relating input-word halting to the empty-tape problem](blank-tape-halting-bridge.md)
- [Simulating a Turing machine along a directed path](directed-path-turing-simulation.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- A. Kuusisto and F. Reiter, [“Emptiness Problems for Distributed Automata”](https://doi.org/10.4204/EPTCS.256.15), GandALF 2017, §2, pp. 212–213 (paths and acceptance), and §5, Theorem 5 and its proof, pp. 216–217.
