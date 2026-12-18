# Global satisfiability over the frames satisfying Γ is undecidable

Let $\Gamma$ be the [degree-guarded grid sentence](degree-guarded-grid-sentence.md). The [global satisfiability problem](../global-satisfiability-over-elementary-frames.md) $\mathcal K_\Gamma$-SAT for unimodal formulas is undecidable: no multi-stack machine [decides](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), given the code of a [unimodal formula](../../kripke-semantics/formula.md) $\varphi$, whether there is a [Kripke model](../../kripke-semantics/kripke-model.md) $(W, R, V)$ with $W$ nonempty and $(W, R)$ [satisfying](../../standard-translation-of-modal-logic/frame-models.md) $\Gamma$ in which $\varphi$ [holds at every world](../../kripke-semantics/valid.md). Here $\Gamma$ is fixed and the formula $\varphi$ is the input.

The page assumes that the propositional variables are $p_0, p_1, \ldots$, and that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source's claims beyond the statement above. Theorem 5 of Michaliszyn, Otop and Witkowski (p. 145) states that, over $\mathcal K_\Gamma$, modal logic has an undecidable global satisfiability problem and an undecidable finite global satisfiability problem; it recalls the result of Michaliszyn and Otop, whose Section VIII opens with the definition of $\Gamma$ and shows there that no algorithm decides global $\mathcal K_\Gamma$-SAT (authors' copy, p. 9). The page states the first part of Theorem 5; the second part is [finite global satisfiability over the frames satisfying Γ is undecidable](finite-global-satisfiability-over-gamma-is-undecidable.md). In the second source, Michaliszyn, Otop and Witkowski, the proof derives the undecidability from Fact 6 (p. 146), with Theorem 4(i), which states that it is undecidable whether a given domino system tiles $\mathbb N \times \mathbb N$ (p. 144). The source fixes neither the propositional variables nor a coding of formulas; the page adds the assumption on the variables and the coding.

## Depends on

- [The degree-guarded grid sentence Γ](degree-guarded-grid-sentence.md)
- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)
- [Global Satisfiable](../../standard-translation-of-modal-logic/global-satisfiable.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Frame Models](../../standard-translation-of-modal-logic/frame-models.md)
- [Global validity in a Kripke model](../../kripke-semantics/valid.md)
- [Modal formulas](../../kripke-semantics/formula.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A domino system tiles ℕ × ℕ exactly when τ and its domino formula are globally satisfiable over Γ](quadrant-tilings-and-global-models-over-gamma.md)
- [Quadrant tiling is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- J. Michaliszyn and J. Otop, "Decidable Elementary Modal Logics", in *2012 27th Annual IEEE Symposium on Logic in Computer Science (LICS 2012)*, IEEE, 2012, pp. 491–500, <https://doi.org/10.1109/LICS.2012.59>; read in the authors' copy (10 unnumbered pages): Section I, p. 2 of that copy, Theorem 3; Section VIII, pp. 9–10, its proof for global satisfiability over $\mathcal K_\Gamma$.
- J. Michaliszyn, J. Otop and P. Witkowski, "Satisfiability vs. Finite Satisfiability in Elementary Modal Logics", in *Proceedings of the Third International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 141–154, <https://doi.org/10.4204/EPTCS.96.11>; read in the published version, which arXiv:1210.2481v1 reproduces with the same page numbers: Section 2, p. 144, the problem global $\mathcal K_\Phi$-SAT; Section 2.1, p. 144, Theorem 4(i); Section 3, p. 145, Theorem 5, and p. 146, Fact 6.
