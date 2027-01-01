# A solution of a bordered domino system makes the defect sentence non-conservative

Let $\mathcal D$ be a [bordered domino system](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md) with [two-variable sentences](two-variable-sentences-of-a-bordered-domino-system.md) $\varphi_1^{\mathcal D}$ and $\varphi_2^{\mathcal D}$, where $\varphi_1^{\mathcal D}$ has the signature $\Sigma_{\mathcal D}$.

**Lemma.** If $\mathcal D$ has a solution, then $\varphi_1^{\mathcal D} \wedge \varphi_2^{\mathcal D}$ does not [conservatively extend](conservative-extensions-and-sigma-entailment.md) $\varphi_1^{\mathcal D}$ for the fragment $\mathrm{FO}^2$: there is a two-variable sentence $\psi$ over $\Sigma_{\mathcal D}$ such that $\varphi_1^{\mathcal D} \wedge \psi$ is satisfiable and $\varphi_1^{\mathcal D} \wedge \varphi_2^{\mathcal D} \wedge \psi$ is not. So the two-variable sentence $\neg\psi$ over $\Sigma_{\mathcal D}$ follows from $\varphi_1^{\mathcal D} \wedge \varphi_2^{\mathcal D}$ but not from $\varphi_1^{\mathcal D}$.

## Depends on

- [Bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md)
- [Two-variable sentences of a bordered domino system](two-variable-sentences-of-a-bordered-domino-system.md)
- [Conservative extensions and Σ-entailment in fragments of first-order logic](conservative-extensions-and-sigma-entailment.md)
- [Two-variable logic and its counting extension](../two-variable-logic-and-its-extensions/two-variable-logic-and-its-counting-extension.md)

## Proof depends on

- [When the defect sentence holds in an extension of a structure](defect-sentence-in-an-extension.md)

## Expansion

A good expansion adds a page for the witness sentence built from a solution, with the two-variable formulas that name a grid position by the lengths of the longest $S_h$-path and $S_v$-path from it, and a page for each half of the lemma: that $\varphi_1^{\mathcal D}$ and the witness have a common model, and that $\varphi_1^{\mathcal D} \wedge \varphi_2^{\mathcal D}$ and the witness have none.

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, *Conservative extensions in guarded and two-variable fragments*, in 44th International Colloquium on Automata, Languages, and Programming (ICALP 2017), LIPIcs 80, 108:1–108:14, 2017, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108). Numbering of the version read, arXiv:1705.10115v1, <https://arxiv.org/abs/1705.10115v1>: Appendix, Lemma 20 and its proof, p. 17. The source supplies the base construction; the modification is derived here.
