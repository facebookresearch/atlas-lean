# The two-variable language with a single monadic predicate letter

Fix two distinct individual variables $x$ and $y$ and a monadic predicate letter $P$ of the [quantified modal language](../quantified-modal-logic-ql.md). The *two-variable language with a single monadic predicate letter* is the set of formulas built from the atomic formulas $P(x)$ and $P(y)$ with $\wedge$, $\neg$, $\Box$, $\forall x$ and $\forall y$, with $\vee$, $\to$, $\exists$ and $\Diamond$ defined as usual; it has no other predicate letter, no constants, no function symbols and no equality. Formulas are identified with natural numbers through a computable coding. A set $L$ of formulas of the quantified modal language is *undecidable in this language* when the set of formulas of the language that belong to $L$ is not [decidable](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's quantified modal language "contains countably many individual variables; countably many predicate letters of every arity; Boolean connectives $\wedge$ and $\neg$; modal connective $\Box$; and a quantifier $\forall$. Formulas as well as the symbols $\vee$, $\rightarrow$, $\exists$, and $\Diamond$ are defined in the usual way." (p. 3). Its abstract describes the fragment as "the two-variable fragment with a single monadic predicate letter, without functional symbols, constants, and equality" (p. 1), and its theorems state undecidability "in the language with two individual variables and a single monadic predicate letter" (pp. 7, 11). The source does not define the phrase further; the page reads it as membership in $L$ of the formulas of the language. The source fixes no coding of formulas by natural numbers; the page uses a computable one.

## Depends on

- [Quantified modal logic $\mathbf{Q}L$](../quantified-modal-logic-ql.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- M. Rybakov and D. Shkatov, "Undecidability of first-order modal and intuitionistic logics with two variables and one monadic predicate letter", *Studia Logica* 107(4):695–717, 2019, doi:[10.1007/s11225-018-9815-7](https://doi.org/10.1007/s11225-018-9815-7); read as [arXiv:1706.05060v5](https://arxiv.org/abs/1706.05060v5), a corrected version of the published paper, whose page numbers are used: the abstract, p. 1, Section 2.1, p. 3 (the quantified modal language), and Theorems 2.6 and 2.11, pp. 7 and 11. Correction: *Studia Logica* 110(2):597–598, 2022, doi:[10.1007/s11225-021-09977-8](https://doi.org/10.1007/s11225-021-09977-8), which corrects the proof of Theorem 2.6 and the formulas of Section 2.3 and points to the arXiv text for the corrected paper.
