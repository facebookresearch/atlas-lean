# Recognizable separability of straight-line string constraints is undecidable

The following decision problem is undecidable: given a finite alphabet $\Sigma$ and two source-normal-form straight-line formulas $\Psi_I$ and $\Psi_E$ over the same ordered variables $x_1, \dots, x_n$, decide whether there is a finite union

$$
S = \bigcup_{j=1}^m L_{j,1} \times \cdots \times L_{j,n},
$$

with every $L_{j,i} \subseteq \Sigma^*$ regular, such that $L(\Psi_I) \subseteq S$ and $S \cap L(\Psi_E) = \emptyset$.

Such finite unions of products are the *recognizable relations*. The source calls them regular relations and writes REG, but they are the recognizable subclass of the synchronized [regular relations](../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/regular-and-automatic-relations/regular-relations.md); the theorem does not claim undecidability for separation by every synchronized regular relation.

## Depends on

- [Separability of straight-line string-constraint solution relations](separability-of-straight-line-string-constraint-solution-relations.md)
- [Regular relations](../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/regular-and-automatic-relations/regular-relations.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- P. A. Abdulla, M. F. Atig, V. Dave and S. N. Krishna, "On the separability problem of string constraints", 31st International Conference on Concurrency Theory (CONCUR 2020), LIPIcs 171, Article 16, 2020, doi:[10.4230/LIPIcs.CONCUR.2020.16](https://doi.org/10.4230/LIPIcs.CONCUR.2020.16): Section 3, the definition of REG separability and Theorem 2; full version arXiv:2005.09489v2, <https://arxiv.org/abs/2005.09489v2>, Appendix B (reduction from deterministic Turing-machine halting).
