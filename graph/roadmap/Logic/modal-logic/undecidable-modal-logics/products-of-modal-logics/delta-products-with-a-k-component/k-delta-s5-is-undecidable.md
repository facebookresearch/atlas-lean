# K ×δ S5 is undecidable

The [δ-product](../delta-products-of-modal-logics.md) $\mathbf K \times^\delta \mathbf{S5}$ is undecidable: no multi-stack machine [decides](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), given the code of a formula $\varphi$, whether $\varphi \in \mathbf K \times^\delta \mathbf{S5}$.

Here $\mathbf K$ is the [modal logic K](../../../normal-modal-logics/k.md), which by [its soundness and completeness](../../../soundness-and-completeness-of-normal-modal-logic/derivable-k-iff.md) is the set of unimodal formulas valid in every frame, and $\mathbf{S5}$ is the normal modal logic with the [extra axioms of S5](../../../normal-modal-logics/s5.md), in the language with $\Diamond_v$. The page assumes that the propositional variables are $P_0, P_1, \dots$, and that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source's claims beyond the statement above. The source contrasts the result with $\mathbf K \times \mathbf{S5}$, which is coNExpTime-complete by M. Marx, *Complexity of products of modal logics*, Journal of Logic and Computation 9 (1999), its reference [24], and whose global consequence relation is decidable in co2NExpTime by R. Schmidt and D. Tishkovsky, *Combining dynamic logic with doxastic modal logics*, Advances in Modal Logic 4 (2003), and F. Wolter, *The product of converse PDL and polymodal K*, Journal of Logic and Computation 10 (2000), its references [33] and [43] (p. 457). The source fixes neither the propositional variables nor a coding of formulas; the page adds the assumption on the variables and the coding.

## Depends on

- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [Extra axioms of the modal logic K](../../../normal-modal-logics/k.md)
- [Soundness and completeness of K](../../../soundness-and-completeness-of-normal-modal-logic/derivable-k-iff.md)
- [Extra axioms of S5](../../../normal-modal-logics/s5.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [K ×δ L is undecidable for every Kripke complete logic L with an ω-fan among its frames](k-delta-l-is-undecidable.md)
- [Soundness and completeness of S5](../../../soundness-and-completeness-of-normal-modal-logic/derivable-s5-iff.md)

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 1, p. 457, the comparison with $\mathbf K \times \mathbf{S5}$; Section 5, p. 468, Corollary 2.
