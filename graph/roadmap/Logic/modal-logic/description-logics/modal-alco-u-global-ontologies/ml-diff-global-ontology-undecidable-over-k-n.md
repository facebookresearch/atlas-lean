# Global-ontology satisfiability of ML_Diff over Kⁿ frames with constant domains is undecidable

For every $n \geq 1$, satisfiability of [$\mathcal{ML}^n_{\mathrm{Diff}}$-concepts](ml-diff-concepts.md) under global ontology over the class of all frames $(W, R_1, \ldots, R_n)$, with constant domains, is undecidable: no multi-stack machine decides, given an $\mathcal{ML}^n_{\mathrm{Diff}}$-concept $C$ and an $\mathcal{ML}^n_{\mathrm{Diff}}$-ontology $\mathcal O$, whether $C$ is satisfied under $\mathcal O$ in some interpretation with constant domains based on a frame $(W, R_1, \ldots, R_n)$.

The page assumes that the concept names are indexed by the natural numbers, that a pair $(C, \mathcal O)$ is written as a bitstring in which each concept name is given by the binary numeral of its index, and that these bitstrings are coded by natural numbers in the standard way; undecidable means that the set of codes of the pairs with answer yes is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states, in one sentence, that the undecidability of concept satisfiability under global ontology for $\mathsf K^n$ with $n \geq 1$ follows from the undecidability of $\mathcal{ML}^n_{\mathrm{Diff}}$, which it credits to Hampson and Kurucz (2012), by the reduction of Theorem 10 (Section 5, p. 89); for $L = \mathsf K^n$, the class $\mathcal C_L$ of frames on which the problem is posed consists of all frames $(W, R_1, \ldots, R_n)$ (p. 88). The page reads the source's undecidability of $\mathcal{ML}^n_{\mathrm{Diff}}$ as the statement above, the problem that the reduction of Theorem 10 (2) maps to concept satisfiability under global ontology for $\mathsf K^n_{\mathcal{ALCO}_u}$ with constant domains. The cited paper states, as its Theorem 2.1, that $\mathbf K^u \times \mathbf{Diff}$ is undecidable (Hampson and Kurucz, p. 341), where $\mathbf K^u$ is the bimodal logic of the Kripke frames $F = (W, R, W \times W)$, whose first relation is arbitrary and whose second relation is all of $W \times W$ (p. 341). The source does not say how inputs are written; the page adds the coding above.

## Depends on

- [Concepts of the one-variable modal logic with the elsewhere quantifier](ml-diff-concepts.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The source gives no proof beyond the citation. Hampson and Kurucz prove their Theorem 2.1 by reducing the non-halting problem for two-counter Minsky machines started with both counters at $0$ to satisfiability over products of frames $(W, R, W \times W)$ with difference frames, through a formula built from each machine. A good expansion gives pages for their theorem and its reduction (with the product of a bimodal and a unimodal frame, extending [products of frames](../../undecidable-modal-logics/products-of-modal-logics/products-and-commutators-of-modal-logics.md), [difference frames](../../undecidable-modal-logics/products-of-modal-logics/products-of-linear-orders-and-difference-frames.md), the logic $\mathbf K_u$ of [normal modal logics with the universal modality](../../unification-and-admissibility/normal-modal-logics-with-the-universal-modality.md) and [global satisfiability over bimodal product frames](../../undecidable-modal-logics/products-of-modal-logics/global-satisfiability-over-product-frames.md) as leads), and for two steps that no source read here states: that their reduction also works for satisfiability of an $\mathcal{ML}^1_{\mathrm{Diff}}$-concept under an $\mathcal{ML}^1_{\mathrm{Diff}}$-ontology over all frames $(W, R_1)$ with constant domains, and that undecidability for $n = 1$ gives undecidability for every $n \geq 1$.

## Sources

- A. Artale, R. Kontchakov, A. Mazzullo and F. Wolter, "Non-rigid designators in modal and temporal free description logics", in *Proceedings of the 21st International Conference on Principles of Knowledge Representation and Reasoning (KR 2024)*, 2024, pp. 82–93, doi:[10.24963/kr.2024/8](https://doi.org/10.24963/kr.2024/8); read in the proceedings PDF, whose page numbers are used: Section 5, pp. 88–89. The extended version, [arXiv:2405.07656v2](https://arxiv.org/abs/2405.07656v2), has the same text on pp. 7–8 and no further proof.
- C. Hampson and A. Kurucz, "On modal products with the logic of 'elsewhere'", in T. Bolander, T. Braüner, S. Ghilardi and L. Moss (eds.), *Advances in Modal Logic*, Volume 9, College Publications, 2012, pp. 339–347; read in the copy at <http://www.aiml.net/volumes/volume9/Hampson-Kurucz.pdf>: Theorem 2.1, p. 341, with its proof, pp. 341–345.
