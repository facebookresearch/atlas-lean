# K4.3 ×δ S5 is undecidable

The [δ-product](../delta-products-of-modal-logics.md) $\mathbf{K4.3} \times^\delta \mathbf{S5}$ is undecidable: no multi-stack machine [decides](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), given the code of a formula $\varphi$, whether $\varphi \in \mathbf{K4.3} \times^\delta \mathbf{S5}$.

Here $\mathbf{K4.3}$ is the source's name for [the unimodal logic of strict linear orders](logic-of-strict-linear-orders.md), in the language with $\Diamond_h$, and $\mathbf{S5}$ is the normal modal logic with the [extra axioms of S5](../../../normal-modal-logics/s5.md), in the language with $\Diamond_v$. The page assumes that the propositional variables are $P_0, P_1, \dots$, and that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states the undecidability of $\mathbf{K4.3} \times^\delta \mathbf{S5}$ and of $\mathbf{K4.3} \times^\delta \mathbf K$ together, as Corollary 3, right after Theorem 4 (p. 475); the page states the first half. The source's claims beyond the statement above: it contrasts the result with the product without the diagonal, $\mathbf{K4.3} \times \mathbf{S5}$, which it reports to be decidable in 2EXPTIME, citing its reference [31], M. Reynolds, *A decidable temporal logic of parallelism*, Notre Dame Journal of Formal Logic 38 (1997), 419–436 (p. 457).

The source fixes neither the propositional variables nor a coding of formulas; the page adds the assumption on the variables and the coding.

## Depends on

- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The unimodal logic of strict linear orders](logic-of-strict-linear-orders.md)
- [Extra axioms of S5](../../../normal-modal-logics/s5.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Lₕ ×δ Lᵥ is undecidable for every Kripke complete Lₕ containing K4.3 with ⟨ω, <⟩ among its frames and every Kripke complete Lᵥ with an ω-fan among its frames](lh-delta-lv-is-undecidable-for-a-k4-3-component.md)
- [Soundness and completeness of S5](../../../soundness-and-completeness-of-normal-modal-logic/derivable-s5-iff.md)

## Sources

- C. Hampson, S. Kikot and A. Kurucz, *The decision problem of modal product logics with a diagonal, and faulty counter machines*, *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 1, p. 457, the comparison with $\mathbf{K4.3} \times \mathbf{S5}$; Section 6, p. 475, Corollary 3.
