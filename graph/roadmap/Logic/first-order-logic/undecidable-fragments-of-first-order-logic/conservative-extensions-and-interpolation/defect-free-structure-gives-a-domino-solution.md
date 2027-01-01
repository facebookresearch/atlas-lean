# A structure that admits no defect gives a solution of a bordered domino system

Let $\mathcal D$ be a [bordered domino system](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md) with [two-variable sentences](two-variable-sentences-of-a-bordered-domino-system.md) $\varphi_1^{\mathcal D}$ and $\varphi_2^{\mathcal D}$, where $\varphi_1^{\mathcal D}$ has the signature $\Sigma_{\mathcal D}$ and $\varphi_2^{\mathcal D}$ adds the unary predicates $P$ and $Q$.

**Lemma.** If some $\Sigma_{\mathcal D}$-structure $\mathfrak A$ satisfies $\varphi_1^{\mathcal D}$ but no structure over $\Sigma_{\mathcal D} \cup \{P, Q\}$ with the same domain that interprets the predicates of $\Sigma_{\mathcal D}$ as $\mathfrak A$ does satisfies $\varphi_2^{\mathcal D}$, then $\mathcal D$ has a solution.

Equivalently, if $\mathcal D$ has no solution, then every $\Sigma_{\mathcal D}$-structure that satisfies $\varphi_1^{\mathcal D}$ can be expanded, by interpreting $P$ and $Q$, to a model of $\varphi_2^{\mathcal D}$.

## Depends on

- [Bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md)
- [Two-variable sentences of a bordered domino system](two-variable-sentences-of-a-bordered-domino-system.md)
- [Conservative extensions and Σ-entailment in fragments of first-order logic](conservative-extensions-and-sigma-entailment.md), for signatures
- [Interpreting a first-order language](../../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md), for structures and interpretations

## Proof depends on

- [When the defect sentence holds in an extension of a structure](defect-sentence-in-an-extension.md), its direction from paths to extensions
- [Reading a solution of a bordered domino system off a grid model](reading-a-domino-solution-off-a-grid-model.md)

## Expansion

The reading of a solution off such a structure has a page, listed above. No further steps need pages. A source check compares the lemma with Lemma 21 of the article cited below.

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, *Conservative extensions in guarded and two-variable fragments*, in 44th International Colloquium on Automata, Languages, and Programming (ICALP 2017), LIPIcs 80, 108:1–108:14, 2017, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108). Numbering of the version read, arXiv:1705.10115v1, <https://arxiv.org/abs/1705.10115v1>: Appendix, Lemma 21 and its proof, p. 17. The source supplies the base construction; the modification is derived here.
