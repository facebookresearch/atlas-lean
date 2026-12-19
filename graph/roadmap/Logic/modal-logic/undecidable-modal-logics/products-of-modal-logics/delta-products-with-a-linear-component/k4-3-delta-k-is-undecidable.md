# K4.3 ×δ K is undecidable

The [δ-product](../delta-products-of-modal-logics.md) $\mathbf{K4.3} \times^\delta \mathbf K$ is undecidable: no multi-stack machine [decides](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), given the code of a formula $\varphi$, whether $\varphi \in \mathbf{K4.3} \times^\delta \mathbf K$.

Here $\mathbf{K4.3}$ is the source's name for [the unimodal logic of strict linear orders](logic-of-strict-linear-orders.md), in the language with $\Diamond_h$, and $\mathbf K$ is the [modal logic K](../../../normal-modal-logics/k.md), in the language with $\Diamond_v$, which by [its soundness and completeness](../../../soundness-and-completeness-of-normal-modal-logic/derivable-k-iff.md) is the set of unimodal formulas valid in every frame. The page assumes that the propositional variables are $P_0, P_1, \dots$, and that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states the undecidability of $\mathbf{K4.3} \times^\delta \mathbf{S5}$ and of $\mathbf{K4.3} \times^\delta \mathbf K$ together, as Corollary 3, right after Theorem 4 (p. 475), and it describes $\mathbf K$ by all frames (p. 457); the page states the second half of the corollary.

The source fixes neither the propositional variables nor a coding of formulas; the page adds the assumption on the variables and the coding.

## Depends on

- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The unimodal logic of strict linear orders](logic-of-strict-linear-orders.md)
- [Extra axioms of the modal logic K](../../../normal-modal-logics/k.md)
- [Soundness and completeness of K](../../../soundness-and-completeness-of-normal-modal-logic/derivable-k-iff.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Lₕ ×δ Lᵥ is undecidable for every Kripke complete Lₕ containing K4.3 with ⟨ω, <⟩ among its frames and every Kripke complete Lᵥ with an ω-fan among its frames](lh-delta-lv-is-undecidable-for-a-k4-3-component.md)
- [Soundness and completeness of K](../../../soundness-and-completeness-of-normal-modal-logic/derivable-k-iff.md)

## Sources

- C. Hampson, S. Kikot and A. Kurucz, *The decision problem of modal product logics with a diagonal, and faulty counter machines*, *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 1, p. 457, the description of $\mathbf K$; Section 6, p. 475, Corollary 3.
