# Bordered domino systems reduce to conservative extensions in two-variable logic

Let $F$ be a fragment of first-order logic that contains every sentence of [two-variable logic](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md) $\mathrm{FO}^2$. For a [bordered domino system](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md) $\mathcal D$, let $\varphi_1^{\mathcal D}$ and $\varphi_2^{\mathcal D}$ be its [two-variable sentences](two-variable-sentences-of-a-bordered-domino-system.md), so that $\varphi_1^{\mathcal D}$ has the signature $\Sigma_{\mathcal D}$, and write $\varphi = \varphi_1^{\mathcal D} \wedge \varphi_2^{\mathcal D}$.

**Theorem.** For every bordered domino system $\mathcal D$, the following are equivalent, where each [notion](conservative-extensions-and-sigma-entailment.md) is taken for the fragment $F$:

1. $\mathcal D$ has no solution;
2. $\varphi$ conservatively extends $\varphi_1^{\mathcal D}$;
3. $\varphi_1^{\mathcal D}$ and $\varphi$ are $\Sigma_{\mathcal D}$-inseparable;
4. $\varphi_1^{\mathcal D}$ $\Sigma_{\mathcal D}$-entails $\varphi$;
5. $\varphi_1^{\mathcal D}$ strongly $\Sigma_{\mathcal D}$-entails $\varphi$.

For the codings below, the maps $\mathcal D \mapsto \varphi_1^{\mathcal D}$, $\mathcal D \mapsto \varphi_2^{\mathcal D}$ and $\mathcal D \mapsto \Sigma_{\mathcal D}$ are computable, so that, with the equivalences above, they give many-one reductions from the set of bordered domino systems without a solution to each of the problems in items 2 to 5, in the sense of [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md). Tiles are natural numbers. The predicate symbols of each arity are taken from a fixed list indexed by the natural numbers, with $U_0, U_1, \ldots$ the unary and $B_0, B_1, \ldots$ the binary ones: $G, O, E_{\rightarrow}, E_{\leftarrow}, E_{\uparrow}, E_{\downarrow}, P, Q$ are $U_0, \ldots, U_7$, the predicate of a tile $s$ is $U_{8+s}$, and $R_h, R_v, S_h, S_v$ are $B_0, \ldots, B_3$. Sentences are coded by a standard Gödel numbering, primitive recursive in both directions; domino systems, signatures, which are finite sets of predicate symbols, and pairs and triples of inputs are coded by the standard primitive recursive list and pairing encodings, with finite sets written as lists. These codings are this page's own.

## Depends on

- [Bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md)
- [Two-variable sentences of a bordered domino system](two-variable-sentences-of-a-bordered-domino-system.md)
- [Conservative extensions and Σ-entailment in fragments of first-order logic](conservative-extensions-and-sigma-entailment.md)
- [Two-variable logic and its counting extension](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md), for many-one reductions

## Proof depends on

- [A solution of a bordered domino system makes the defect sentence non-conservative](domino-solution-gives-a-non-conservative-extension.md)
- [A structure that admits no defect gives a solution of a bordered domino system](defect-free-structure-gives-a-domino-solution.md)
- [Expanding every model gives strong Σ-entailment](expanding-models-gives-strong-sigma-entailment.md), for the step from item 1 to item 5
- [Σ-entailment passes to smaller fragments and signatures](sigma-entailment-in-smaller-fragments.md), for the step from item 5 to item 4 and for passing between $F$ and $\mathrm{FO}^2$
- [A sentence is inseparable from a stronger one exactly when it Σ-entails it](inseparability-from-a-stronger-sentence.md), for items 2, 3 and 4
- [The sentences of a bordered domino system are computed primitive recursively](bordered-domino-sentences-are-primitive-recursive.md), for the reductions

## Expansion

The steps between the items and the computability of the maps have pages of their own, listed above. It remains to compare the equivalences with Lemmas 20 and 21 and Theorem 8 of the paper cited below, which are stated for its own form of the two sentences.

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, *Conservative extensions in guarded and two-variable fragments*, in 44th International Colloquium on Automata, Languages, and Programming (ICALP 2017), LIPIcs 80, 108:1–108:14, 2017, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108). Numbering of the version read, arXiv:1705.10115v1, <https://arxiv.org/abs/1705.10115v1>: Appendix, p. 15, where the source announces that $\mathcal D$ has a solution exactly when $\varphi$ fails to extend $\varphi_1^{\mathcal D}$ conservatively, and p. 17, where Theorem 8 follows from Lemmas 20 and 21; Section 2, the reductions between the four problems and the definition of strong $\Sigma$-entailment, p. 4. The source supplies the base construction; the modification is derived here.
