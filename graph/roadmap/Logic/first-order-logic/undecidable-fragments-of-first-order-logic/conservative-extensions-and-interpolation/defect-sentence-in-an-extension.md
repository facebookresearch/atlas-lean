# When the defect sentence holds in an extension of a structure

Let $\mathcal D$ be a [bordered domino system](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md) with [two-variable sentences](two-variable-sentences-of-a-bordered-domino-system.md) $\varphi_1^{\mathcal D}$ and $\varphi_2^{\mathcal D}$ over the signatures $\Sigma_{\mathcal D}$ and $\Sigma_{\mathcal D} \cup \{P, Q\}$, and let $\mathfrak A$ be a $\Sigma_{\mathcal D}$-structure. A $\{P, Q\}$-extension of $\mathfrak A$ is a structure over $\Sigma_{\mathcal D} \cup \{P, Q\}$ that has the same domain as $\mathfrak A$ and interprets the predicates of $\Sigma_{\mathcal D}$ as $\mathfrak A$ does.

An $R_h/R_v$-path of $\mathfrak A$ is a finite or infinite sequence $a_0, a_1, a_2, \ldots$ of elements, possibly with repetitions, in which every pair $(a_k, a_{k+1})$ of consecutive elements lies in $R_h^{\mathfrak A} \cup R_v^{\mathfrak A}$; it starts at $a_0$, and a finite path may consist of $a_0$ alone. Call an element $a$ an open corner when it has elements $b_1, b_2$ with $(a, b_1) \in R_h^{\mathfrak A}$ and $(a, b_2) \in R_v^{\mathfrak A}$ such that no element $c$ satisfies both $(b_1, c) \in R_v^{\mathfrak A}$ and $(b_2, c) \in R_h^{\mathfrak A}$.

**Lemma.** Some $\{P, Q\}$-extension of $\mathfrak A$ satisfies $\varphi_2^{\mathcal D}$ if and only if some element of $O^{\mathfrak A}$ starts an infinite $R_h/R_v$-path, or a finite $R_h/R_v$-path whose last element is an open corner.

## Depends on

- [Bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md)
- [Two-variable sentences of a bordered domino system](two-variable-sentences-of-a-bordered-domino-system.md)
- [Conservative extensions and Σ-entailment in fragments of first-order logic](conservative-extensions-and-sigma-entailment.md), for signatures
- [Interpreting a first-order language](../../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md), for structures and interpretations

## Proof depends on

- [The defect sentence gives an infinite path or a path to an open corner](defect-sentence-gives-a-path.md), for the direction from an extension to a path
- [Marking a path makes the defect sentence true](marking-a-path-satisfies-the-defect-sentence.md), for the direction from a path to an extension

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, *Conservative extensions in guarded and two-variable fragments*, in 44th International Colloquium on Automata, Languages, and Programming (ICALP 2017), LIPIcs 80, 108:1–108:14, 2017, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108). Numbering of the version read, arXiv:1705.10115v1, <https://arxiv.org/abs/1705.10115v1>: Appendix, Lemma 19 and the definitions before it, p. 16, where open corners are called roots of non-closing grid cells. The source supplies the defect sentence and these notions. The version read states the lemma without proof (Appendix, p. 16); the proof is derived here.
