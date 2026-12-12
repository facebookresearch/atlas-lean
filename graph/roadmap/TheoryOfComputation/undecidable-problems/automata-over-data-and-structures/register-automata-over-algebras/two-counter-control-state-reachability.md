# Control-state reachability for two zero-tested counters is undecidable

No algorithm decides the following problem on all inputs. Given a finite two-counter machine with a total zero-test table and two designated states $q_0,q_f$, does a finite run starting at $(q_0,0,0)$ reach $(q_f,c_1,c_2)$ for some $c_1,c_2\in\mathbb N$? Each step tests both counters for zero and adds $-1$, $0$ or $1$ to each; it can decrement only a positive counter. There is no halting condition on $q_f$.

## Depends on

- [Two-counter machines with a total zero-test table](zero-tested-two-counter-table.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [A total zero-test table preserves reachability of a program’s halt label](halt-label-in-the-total-table.md)

## Sources

- M. L. Minsky, [“Recursive Unsolvability of Post’s Problem of ‘Tag’ and Other Topics in Theory of Turing Machines”](https://www.wolframscience.com/prizes/tm23/images/Minsky.pdf), *Annals of Mathematics* 74 (1961), pp. 437–455, §3, Theorem Ia, p. 449: universality for programs with two counters, increment-and-jump and conditional decrement with two successor labels. The theorem uses an encoded input, not two initially zero counters.
- R. Niskanen, I. Potapov and J. Reichert, [“Undecidability of Two-Dimensional Robot Games”](https://doi.org/10.4230/LIPIcs.MFCS.2016.73), MFCS 2016, §2, p. 73:4, the paragraphs before Theorem 1: the undecidable problem starts at $(s_0,0,0)$ and asks whether the unique run reaches the sink label, regardless of the counter values. The total-table presentation of that problem is the proof prerequisite above.
- A. Boiret, R. Piórkowski and J. Schmude, [“Reducing Transducer Equivalence to Register Automata Problems Solved by ‘Hilbert Method’”](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48), FSTTCS 2018, §4, p. 48:12, the reachability problem and undecidability recalled immediately after Definition 18.
