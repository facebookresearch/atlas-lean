# The boundedness problem for two-counter Minsky machines is undecidable

Whether the counters of a two-counter Minsky machine, started in its initial state with both counters zero, stay below some bound along its execution is undecidable.

Let $P$ be a [two-register Minsky program](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) with initial instruction label $q_0$. Its deterministic run starts at $\langle q_0, 0, 0\rangle$. The program is *bounded* from this initial configuration if there is a natural number $c'$ such that $c_1 + c_2 \le c'$ for every configuration $\langle q, c_1, c_2\rangle$ along the run.

**Theorem.** The boundedness problem for two-register Minsky programs with the zero initial configuration is undecidable: no algorithm decides, given $P$ and $q_0$, whether $P$ is bounded from $\langle q_0, 0, 0\rangle$ (Theorem 5 of the source).

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Proof outline

For the proof the source uses the analogous deterministic model with $m$ counters, one increment or test-and-decrement instruction at each nonfinal control state, and one run from a fixed initial configuration. It first shows that boundedness of three-counter machines is undecidable, by adding to a two-counter machine a third counter that counts its steps, which stays bounded exactly when the execution is finite (Theorem 1). It then simulates three counters by two, holding $2^{x_1} 3^{x_2} 5^{x_3}$ in one counter, so that the simulating machine is bounded exactly when the simulated one is (Theorems 2 and 3), and finally reduces an arbitrary initial configuration to the zero one by a prefix that first empties both counters and then sets them to the required values (Theorem 5).

## Sources

- E. V. Kuzmin and D. Yu. Chalyy, "O razreshimosti problem ogranichennosti dlya schetchikovykh mashin Minskogo" (On the decidability of boundedness problems for Minsky counter machines, in Russian), *Modelirovanie i Analiz Informatsionnykh Sistem* (Modeling and Analysis of Information Systems) 15(1):16–26, 2008: Section 2, pp. 17–20 (definitions, Theorems 1–3 and 5 with their proofs). English translation: "Decidability of boundedness problems for Minsky counter machines", *Automatic Control and Computer Sciences* 44(7):387–397, 2010, which Beneš, Bezděk, Larsen and Srba cite for this result; the numbering here is that of the Russian original.
