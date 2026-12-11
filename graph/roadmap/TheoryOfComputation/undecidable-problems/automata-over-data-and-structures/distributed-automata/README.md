# Distributed automata

Distributed automata run one finite-state machine on every node of a directed graph, nodes updating their states in synchronous
rounds from the states of their incoming neighbors. Their emptiness problem is undecidable, already on directed paths and for
automata whose state diagram has no cycles except self-loops. A *forgetful* automaton, by contrast, updates a vertex without
using its own current state. With explicit transition tables its emptiness problem is decidable in logarithmic space, and on
finite directed paths pointed at their last vertex these automata recognize exactly the languages of finite word automata
(on nonempty words). See A. Kuusisto and F. Reiter, [GandALF 2017](https://doi.org/10.4204/EPTCS.256.15), §3, Proposition 2,
and §4, Theorem 4 ([conference text](https://arxiv.org/abs/1705.02609v2); [journal version](https://doi.org/10.1016/j.ic.2019.104503),
*Information and Computation* 272 (2020), article 104503).

The [fixed-machine undecidability theorem](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
varies the input word, while Kuusisto and Reiter vary the machine and start it on a blank tape. A proposed way to connect
these problems is to build, for each word, a machine that first writes that word and then simulates the fixed machine.
The construction must specify how the simulated tape and head are represented at the left boundary and prove that the new
machine reaches its designated halting state exactly when the fixed machine halts on the word.

- [Graph](graph.md)
- [Pointed Graph Data](pointed-graph-data.md)
- [Isomorphic](isomorphic.md)
- [Pointed Graph](pointed-graph.md)
- [Automaton](automaton.md)
- [Initialized Automaton](initialized-automaton.md)
- [Distributed Automata Data](distributed-automata-data.md)
- [Distributed automata](distributed-automata.md)
- [Specifying the empty-tape machine model](blank-tape-halting.md)
- [Relating input-word halting to the empty-tape problem](blank-tape-halting-bridge.md)
- [Simulating a Turing machine along a directed path](directed-path-turing-simulation.md)
- [Undecidability of emptiness on directed paths](directed-path-emptiness-undecidable.md)
- [Monovisioned distributed automata](monovisioned-automaton.md)
- [Preserving path acceptance with a monovisioned automaton](monovisioned-path-preservation.md)
- [A nonempty distributed-automaton language contains a pointed tree](pointed-tree-witness.md)
- [A nonempty monovisioned language contains a pointed path](monovisioned-path-witness.md)
- [Undecidability of emptiness on pointed graphs](pointed-graph-emptiness-undecidable.md)
- [Emptiness of quasi-acyclic distributed automata is undecidable](emptiness-of-quasi-acyclic-distributed-automata.md)
- [Labeled Graph](labeled-graph.md)
- [Distributed machine](dist-machine.md)
- [Neighbor Count](neighbor-count.md)
- [Steps To](steps-to.md)
- [Is Schedule](is-schedule.md)
- [Is Run](is-run.md)
- [Induced By](induced-by.md)
- [Is Accepting Config](is-accepting-config.md)
- [Is Rejecting Config](is-rejecting-config.md)
- [Is Accepting Run](is-accepting-run.md)
- [Is Rejecting Run](is-rejecting-run.md)
- [Scheduler](scheduler.md)
- [Is Fair Run](is-fair-run.md)
- [Is Consistent](is-consistent.md)
- [Distributed automaton with a scheduler](dist-auto.md)
- [Accepts](accepts.md)
- [Accepted Language](accepted-language.md)
- [Detection](detection.md)
- [Acceptance Mode](acceptance-mode.md)
- [Selection Mode](selection-mode.md)
- [Fairness Mode](fairness-mode.md)
- [Is Existence Detection](is-existence-detection.md)
- [Is Counting Detection](is-counting-detection.md)
- [Is Halting Acceptance](is-halting-acceptance.md)
- [Is Synchronous](is-synchronous.md)
- [Is Liberal](is-liberal.md)
- [Is Exclusive](is-exclusive.md)
- [Is Weakly Fair](is-weakly-fair.md)
- [Is Strongly Fair Schedule](is-strongly-fair-schedule.md)
- [Is Strongly Fair](is-strongly-fair.md)
- [Parameters of a class of distributed automata](param-quad.md)
- [Class with liberal selection](liberal-quad.md)
- [Membership in a class of distributed automata](in-class.md)
- [Expressive power of a class of distributed automata](class-power.md)
- [Classes of distributed automata with the same expressive power](same-power.md)
- [The seven classes of distributed automata](seven-class-set.md)
- [Distributed automata with schedulers collapse into seven classes of distinct expressive power](dist-auto-seven-classes.md)
- [Emptiness of distributed automata with schedulers is undecidable for six of seven classes](emptiness-of-distributed-automata-with-schedulers.md)
