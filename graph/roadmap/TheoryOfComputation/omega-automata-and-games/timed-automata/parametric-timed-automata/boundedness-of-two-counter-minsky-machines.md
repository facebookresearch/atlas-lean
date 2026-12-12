# The boundedness problem for two-counter Minsky machines is undecidable

Whether the counters of a two-counter Minsky machine, started in its initial state with both counters zero, stay below some bound along its execution is undecidable.

**Definitions.** A *Minsky machine* with $m$ counters is a triple $M = (\{q_0, \dots, q_n\}, \{x_1, \dots, x_m\}, \{\delta_0, \dots, \delta_{n-1}\})$ of states $q_0, \dots, q_n$, with initial state $q_0$ and final state $q_n$, counters $x_1, \dots, x_m$, which hold natural numbers, and one transition rule $\delta_i$ for each state $q_i$ with $0 \le i \le n - 1$. Each rule has one of two forms, for some $1 \le j \le m$ and $0 \le k, l \le n$:

- $q_i$: $x_j := x_j + 1$; goto $q_k$;
- $q_i$: if $x_j > 0$ then ($x_j := x_j - 1$; goto $q_k$) else goto $q_l$.

A *configuration* is a tuple $(q_i, c_1, \dots, c_m)$ of a state and natural numbers, the values of the counters. Since each state has at most one rule, $M$ has a single *execution* $s_0 \to s_1 \to s_2 \to \cdots$ from an initial configuration $s_0$, given by the rules; $M$ *halts* if the execution contains a configuration with state $q_n$. The machine is *bounded* from the initial configuration $s_0$ if there is a natural number $c'$ such that $c_1 + \dots + c_m \le c'$ for every configuration $(q, c_1, \dots, c_m)$ of the execution from $s_0$ (Section 2 of the source).

**Theorem.** The boundedness problem for two-counter Minsky machines with the zero initial configuration is undecidable: no algorithm decides, given a Minsky machine $M$ with two counters, whether $M$ is bounded from $(q_0, 0, 0)$ (Theorem 5 of the source).

The source first shows that boundedness of three-counter machines is undecidable, by adding to a two-counter machine a third counter that counts its steps, which stays bounded exactly when the execution is finite (Theorem 1). It then simulates three counters by two, holding $2^{x_1} 3^{x_2} 5^{x_3}$ in one counter, so that the simulating machine is bounded exactly when the simulated one is (Theorems 2 and 3), and finally reduces an arbitrary initial configuration to the zero one by a prefix that first empties both counters and then sets them to the required values (Theorem 5).

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- E. V. Kuzmin and D. Yu. Chalyy, "O razreshimosti problem ogranichennosti dlya schetchikovykh mashin Minskogo" (On the decidability of boundedness problems for Minsky counter machines, in Russian), *Modelirovanie i Analiz Informatsionnykh Sistem* (Modeling and Analysis of Information Systems) 15(1):16–26, 2008: Section 2, pp. 17–20 (definitions, Theorems 1–3 and 5 with their proofs). English translation: "Decidability of boundedness problems for Minsky counter machines", *Automatic Control and Computer Sciences* 44(7):387–397, 2010, which Beneš, Bezděk, Larsen and Srba cite for this result; the numbering here is that of the Russian original.
