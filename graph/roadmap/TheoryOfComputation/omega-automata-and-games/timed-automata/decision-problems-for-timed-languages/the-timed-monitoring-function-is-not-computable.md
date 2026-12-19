# The timed monitoring function is not computable

No algorithm takes a timed Büchi automaton and an observation and returns the verdict for the property the automaton defines.

**Theorem.** The function "given a [timed Büchi automaton](../timed-buchi-automata.md) $\mathcal{A}$ and an [observation](the-timed-monitoring-function.md) $(\rho, t)$, return $V_{L(\mathcal{A})}(\rho, t)$" is not computable.

For every property $\varphi$ one has $V_\varphi(\varepsilon, 0) = \top$ exactly when $\varphi$ contains every infinite timed word, so computing the function would decide universality. Here $L(\mathcal{A})$ is the set of the source's infinite timed words accepted by $\mathcal{A}$, runs being as on the linked page. The automaton is part of the input; the source leaves open whether the function is computable for each fixed automaton.

## Depends on

- [Observations and the timed monitoring function](the-timed-monitoring-function.md)
- [Timed Büchi automata and timed regular languages](../timed-buchi-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of timed automata is undecidable](../universality-of-timed-automata-is-undecidable.md)

## Expansion

The reduction is from universality of timed Büchi automata over the source's infinite timed words — non-decreasing nonnegative timestamps, so a first letter at time $0$, simultaneous letters and convergent time are all allowed. The page linked above states universality for timed words with strictly increasing, divergent timestamps, so a page for the source's convention is what this result needs; no source read here states it in that form.

## Sources

- T. M. Grosen, S. Kauffman, K. G. Larsen and M. Zimmermann, "Time for Timed Monitorability", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics 348, article 19, 2025, doi:[10.4230/LIPIcs.CONCUR.2025.19](https://doi.org/10.4230/LIPIcs.CONCUR.2025.19), whose numbering is used; also read in arXiv:2504.10008v3, which numbers the results differently: Theorem 13 (Ineffectiveness of Timed Monitoring) with its proof, which arXiv v3 numbers Theorem 1.
