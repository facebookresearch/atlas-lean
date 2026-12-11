# Control-state reachability for two zero-tested counters is undecidable

No algorithm decides the following problem on all inputs. Given a finite two-counter machine with a total zero-test table and two designated states $q_0,q_f$, does a finite run starting at $(q_0,0,0)$ reach $(q_f,c_1,c_2)$ for some $c_1,c_2\in\mathbb N$? Each step tests both counters for zero and adds $-1$, $0$ or $1$ to each; it can decrement only a positive counter. There is no halting condition on $q_f$.

## Depends on

- [Two-counter machines with a total zero-test table](zero-tested-two-counter-table.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Expansion

Identify a proof of the reachability lower bound for this instruction table. In relating it to two-counter universality, account for the instruction conventions, the two initially zero counters and the test for reaching a state rather than for halting with prescribed counter values.

## Sources

- A. Boiret, R. Piórkowski and J. Schmude, [“Reducing Transducer Equivalence to Register Automata Problems Solved by ‘Hilbert Method’”](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48), FSTTCS 2018, §4, p. 48:12, the reachability problem and undecidability recalled immediately after Definition 18.
