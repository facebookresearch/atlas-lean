# Expanding every model gives strong Σ-entailment

Let $F$ be a fragment of first-order logic, $\varphi_1$ and $\varphi_2$ two $F$-sentences and $\Sigma$ a signature. As on the page on [Σ-entailment](conservative-extensions-and-sigma-entailment.md), signatures are finite sets of predicates, equality belongs to no signature, and $\mathrm{sig}(\varphi)$ is the set of predicates of $\varphi$.

**Lemma.** Suppose that for every structure $\mathfrak A$ over $\mathrm{sig}(\varphi_1) \cup \Sigma$ that satisfies $\varphi_1$ there is a structure $\mathfrak B$ over $\mathrm{sig}(\varphi_2) \cup \Sigma$ that satisfies $\varphi_2$, has the same domain as $\mathfrak A$, and interprets every predicate of $\Sigma$ as $\mathfrak A$ does. Then $\varphi_1$ strongly $\Sigma$-entails $\varphi_2$ for the fragment $F$.

The hypothesis does not mention $F$, so under it the conclusion holds for every fragment of first-order logic that contains $\varphi_1$ and $\varphi_2$.

## Depends on

- [Conservative extensions and Σ-entailment in fragments of first-order logic](conservative-extensions-and-sigma-entailment.md)
- [Interpreting a first-order language](../../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md), for structures and interpretations

## Proof depends on

- The truth of a sentence in a structure depends only on the domain and on the interpretations of the predicates that occur in the sentence (`FirstOrder.Language.LHom.realize_onSentence` in Mathlib, for the inclusion of a smaller language in a larger one).

## Expansion

Compare the statement with the definition of strong Σ-entailment in the paper cited below, and with the model-theoretic form of conservativity in the literature on description logics.

## Related topics

- [A model conservative extension is a strong conservative extension](../../../modal-logic/quantified-modal-logics/conservative-extensions-and-uniform-interpolants/model-conservative-extensions-are-strong.md), the counterpart for one-variable first-order modal logics

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, *Conservative extensions in guarded and two-variable fragments*, in 44th International Colloquium on Automata, Languages, and Programming (ICALP 2017), LIPIcs 80, 108:1–108:14, 2017, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108). In the numbering of the long version arXiv:1705.10115v1: the definition of strong $\Sigma$-entailment, Section 2, p. 4, for the notion.
- The statement and its proof are derived here.
