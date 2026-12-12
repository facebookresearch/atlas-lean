# Strong and weak monitorability are undecidable for timed Büchi automata

No algorithm decides, for a property given by a timed Büchi automaton, whether a verdict can always still be reached, nor whether one can be reached at all.

**Theorem.** [Strong and weak monitorability](strong-and-weak-timed-monitorability.md) are undecidable for properties given by [timed Büchi automata](../timed-buchi-automata.md).

**Corollary.** Strong and weak $(\rho, t)$-monitorability are undecidable for properties given by timed Büchi automata, even for a fixed observation $(\rho, t)$.

## Depends on

- [Strong and weak timed monitorability](strong-and-weak-timed-monitorability.md)
- [Observations and the timed monitoring function](the-timed-monitoring-function.md)
- [Timed Büchi automata and timed regular languages](../timed-buchi-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of timed automata is undecidable](../universality-of-timed-automata-is-undecidable.md)

## Expansion

The source's proof adapts, to the timed setting, the reduction of Diekert, Muscholl and Walukiewicz for untimed Büchi automata: from a complete nondeterministic timed automaton over finite words it builds, with a fresh letter and three new locations, a timed Büchi automaton whose language is strongly monitorable exactly when that automaton accepts every finite timed word; weak monitorability goes through a variant that asks only for the verdict $\top$. Those constructions are carried by the paper's automaton figures and are not stated here. The reduction for strong monitorability uses universality of timed automata over *finite* timed words, while the page linked above treats timed Büchi automata on infinite words; a page for the finite-word form, in this source's convention, is what the breakdown still needs.

## Sources

- T. M. Grosen, S. Kauffman, K. G. Larsen and M. Zimmermann, "Time for Timed Monitorability", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics 348, article 19, 2025, doi:[10.4230/LIPIcs.CONCUR.2025.19](https://doi.org/10.4230/LIPIcs.CONCUR.2025.19), whose numbering is used; also read in arXiv:2504.10008v3, which numbers the results differently: Theorem 14 with its proof and Corollary 15, which arXiv v3 numbers Theorem 2 and Corollary 1.
