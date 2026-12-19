# Strong and weak monitorability are undecidable for timed Büchi automata

No algorithm decides, for a property given by a timed Büchi automaton, whether a verdict can always still be reached, nor whether one can be reached at all.

**Theorem.** [Strong and weak monitorability](strong-and-weak-timed-monitorability.md) are undecidable for properties given by [timed Büchi automata](../timed-buchi-automata.md).

Here $L(\mathcal{A})$ is the set of the source's infinite timed words accepted by $\mathcal{A}$, runs being as on the linked page.

**Corollary.** Strong and weak $(\rho, t)$-monitorability are undecidable for properties given by timed Büchi automata, even for a fixed observation $(\rho, t)$.

## Depends on

- [Strong and weak timed monitorability](strong-and-weak-timed-monitorability.md)
- [Observations and the timed monitoring function](the-timed-monitoring-function.md)
- [Timed Büchi automata and timed regular languages](../timed-buchi-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of timed automata is undecidable](../universality-of-timed-automata-is-undecidable.md)

## Expansion

The source's proof adapts, to the timed setting, the reduction of Diekert, Muscholl and Walukiewicz for untimed Büchi automata: from a complete nondeterministic timed automaton over finite words it builds, with a fresh letter and three new locations, a timed Büchi automaton whose language is strongly monitorable exactly when that automaton accepts every finite timed word; weak monitorability goes through a variant that asks only for the verdict $\top$. Those constructions are carried by the paper's automaton figures and are not stated here. Two universality results the proof uses have no page in this source's convention, whose timed words have non-decreasing nonnegative timestamps. For *finite* timed words, which the strong-monitorability reduction uses, the result is settled in that convention: Ouaknine and Worrell prove it over weakly monotonic time with delays allowed to be zero (LICS 2004, Theorem 21 with their Remark 5), and Adams, Ouaknine and Worrell sharpen it, "Over weakly monotonic time, the universality problem is undecidable for timed automata with a single state, a single-event alphabet, and using clock constants 0 and 1 only" (FORMATS 2007, Theorem 1); a page for it should cite those. For the *infinite* words of the weak case, the page linked above uses strictly increasing divergent timestamps, and no source read here states universality over the source's words.

## Sources

- T. M. Grosen, S. Kauffman, K. G. Larsen and M. Zimmermann, "Time for Timed Monitorability", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics 348, article 19, 2025, doi:[10.4230/LIPIcs.CONCUR.2025.19](https://doi.org/10.4230/LIPIcs.CONCUR.2025.19), whose numbering is used; also read in arXiv:2504.10008v3, which numbers the results differently: Theorem 14 with its proof and Corollary 15, which arXiv v3 numbers Theorem 2 and Corollary 1.
