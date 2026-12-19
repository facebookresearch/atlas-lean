# Non-halting of deterministic two-counter machines is not recursively enumerable

Consider a finite deterministic machine with two natural-number counters, both initially zero, and a specified initial state. Each state either halts, increments one counter and takes its prescribed transition, or tests one counter: on zero it takes the zero branch without changing the counter, and otherwise it decrements the counter and takes the other branch. The other counter is unchanged.

The set of such machines whose computation is infinite is not recursively enumerable: no algorithm accepts exactly the descriptions of the machines that run forever.

## Depends on

- [Two-register Minsky programs and their steps](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Non-halting is not recognizable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-co-recognizable-halting.md)
- [Recognizability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)

## Sources

- M. Ummels and D. Wojtczak, [“The complexity of Nash equilibria in stochastic multiplayer games”](https://arxiv.org/pdf/1109.4017v2#page=26), *Logical Methods in Computer Science* 7(3:20), 2011, §4.3, pp. 26–27: machine, initial configuration and non-halting problem immediately before Theorem 4.9.
