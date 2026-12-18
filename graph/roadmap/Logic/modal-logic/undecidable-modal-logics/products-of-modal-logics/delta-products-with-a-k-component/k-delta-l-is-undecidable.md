# K ×δ L is undecidable for every Kripke complete logic L with an ω-fan among its frames

Let $L$ be a unimodal logic in the language with $\Diamond_v$ that is Kripke complete and such that some $\omega$-fan is a frame for $L$. Then the [δ-product](../delta-products-of-modal-logics.md) $\mathbf K \times^\delta L$ is undecidable: no multi-stack machine [decides](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), given the code of a formula $\varphi$, whether $\varphi \in \mathbf K \times^\delta L$.

Here $\mathbf K$ is the [modal logic K](../../../normal-modal-logics/k.md), which by [its soundness and completeness](../../../soundness-and-completeness-of-normal-modal-logic/derivable-k-iff.md) is the set of unimodal formulas valid in every frame, so that $\mathbf K \times^\delta L$ is the set of formulas valid in every δ-product $\mathfrak F_h \times^\delta \mathfrak F$ of a unimodal frame $\mathfrak F_h$ and a frame $\mathfrak F$ for $L$. The page assumes that the propositional variables are $P_0, P_1, \dots$, and that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source's claims beyond the statement above. The source notes that a variant of the tick or chessboard trick extends the proof without difficulty to show that $\mathbf T \times^\delta L$ is undecidable, $\mathbf T$ being the unimodal logic of the reflexive frames (pp. 472–473). The source takes $\mathbf K$ to be the logic of the class of all unimodal frames (p. 457) and calls a logic undecidable when membership of a given formula in it is undecidable (p. 462). Its proof reduces CM non-termination to satisfiability in $L_h \times^\delta L_v$ (p. 468) and derives the theorem from Proposition 3 and Lemmas 2.3 and 2.4 (p. 472). The source fixes neither the propositional variables nor a coding of formulas; the page adds the assumption on the variables and the coding.

## Depends on

- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [Extra axioms of the modal logic K](../../../normal-modal-logics/k.md)
- [Soundness and completeness of K](../../../soundness-and-completeness-of-normal-modal-logic/derivable-k-iff.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The non-termination problem for counter machines](counter-machine-non-termination.md)
- [Two-counter machines are universal](../../../../../TheoryOfComputation/models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-counter-machines-are-universal.md)
- [Grid generation in δ-products](grid-generation-in-delta-products.md)
- [A model of the grid and run formulas yields lossy and insertion-error runs along one instruction sequence](run-emulation-in-delta-product-models.md)
- [A reliable run along an instruction sequence exists if and only if lossy and insertion-error runs along it exist](faulty-approximation-of-reliable-runs.md)
- [An infinite reliable run gives a model of the grid and run formulas on the δ-product of the spy-point successor frame with any ω-fan](soundness-of-the-run-formula.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/not.md)

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 1, p. 457, the description of $\mathbf K$; Section 2, pp. 460–462, δ-products of logics, $L$-validity and $L$-satisfiability; Section 5, p. 468, Theorem 2, and pp. 468–472, its proof; pp. 472–473, the remark on $\mathbf T \times^\delta L$.
