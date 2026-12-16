# The semilattice logic S in ∧, ∨ and → is undecidable

Let $\mathcal{L}$ be the set of formulas built from the propositional letters by $\wedge$, $\vee$ and $\to$, and let $\mathsf{S} \subseteq \mathcal{L}$ be the [semilattice logic](../positive-relevant-logics-and-routley-meyer-frames.md), the set of formulas valid on every semilattice frame. Then $\mathsf{S}$ is not decidable.

The page assumes that the propositional letters are $p_0, p_1, \dots$, one for each natural number, and that formulas of $\mathcal{L}$ are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula. A set of formulas is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. The statement is Theorem 6.2 (p. 24), which the source derives from its Theorem 6.1 because $(\mathcal{P}_{\mathrm{fin}}(\mathbb{N}), \cup, \varnothing)$ is a semilattice (p. 24). The language $\mathcal{L}$ is that of Definition 2.1 (p. 3), and $\mathsf{S}$ is the set of formulas valid on every semilattice frame, where a formula is valid on a frame $(S, \sqcup, 0)$ when it is true at $0$ in every model over the frame (p. 7). The source fixes no enumeration of the propositional letters and no coding of formulas; the page adds the letters $p_0, p_1, \dots$ and the coding above.

## Depends on

- [Positive relevant logics and Routley–Meyer frames](../positive-relevant-logics-and-routley-meyer-frames.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Positive relevant logics between TWJ⁺ and the logic of finite sets are undecidable](../positive-relevant-logics-undecidability/logics-between-twj-and-finite-sets-are-undecidable.md)
- [System inclusions](../system-inclusions.md)
- [Logic inclusions](../logic-inclusions.md)

## Sources

- S. B. Knudstorp, "Undecidability in relevant logic", *The Journal of Symbolic Logic*, First View, pp. 1–27, published online 25 November 2026, [doi:10.1017/jsl.2026.10277](https://doi.org/10.1017/jsl.2026.10277); read in the published open-access version, whose page and theorem numbers are used here: Section 2.1, Definition 2.1, p. 3; Section 2.2, the definition of $\mathsf{S}$, p. 7; and Section 6, Theorem 6.2, p. 24.
