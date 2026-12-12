# Strong and weak monitorability are decidable for deterministic timed Muller automata

For a property given by a deterministic timed Muller automaton, both forms of monitorability can be decided.

**Theorem.** [Strong and weak $(\rho, t)$-monitorability](strong-and-weak-timed-monitorability.md) are decidable for properties given by deterministic [timed Muller automata](../timed-muller-automata.md).

**Corollary.** Strong and weak monitorability are decidable for properties given by deterministic timed Muller automata.

Here $L(\mathcal{A})$ is the set of the source's infinite timed words accepted by $\mathcal{A}$, runs being as on the linked page.

## Remarks

The source's claims beyond the statement above. "The key difference to TBA, for which we have shown that monitorability is undecidable, is that they are trivially closed under complement [3], which we rely on in our proof. This again demonstrates the importance of having automata for the property and its complement, as noted throughout this paper." (published article, Section 4, page 11).

## Depends on

- [Strong and weak timed monitorability](strong-and-weak-timed-monitorability.md)
- [Timed Muller automata](../timed-muller-automata.md)
- [Deterministic timed automata](../deterministic-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- T. M. Grosen, S. Kauffman, K. G. Larsen and M. Zimmermann, "Time for Timed Monitorability", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics 348, article 19, 2025, doi:[10.4230/LIPIcs.CONCUR.2025.19](https://doi.org/10.4230/LIPIcs.CONCUR.2025.19), whose numbering is used; also read in arXiv:2504.10008v3, which numbers the results differently: Theorem 19 with its proof and Corollary 20, which arXiv v3 numbers Theorem 3 and Corollary 2.
