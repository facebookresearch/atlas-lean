# Finite global satisfiability over the frames satisfying Γ is undecidable

Let $\Gamma$ be the [degree-guarded grid sentence](degree-guarded-grid-sentence.md). Michaliszyn, Otop and Witkowski state, as the second part of Theorem 5 (p. 145), which they recall from Michaliszyn and Otop, that the [finite global satisfiability problem](../global-satisfiability-over-elementary-frames.md) $\mathcal K_\Gamma$-FINSAT for unimodal formulas is undecidable: that no multi-stack machine [decides](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), given the code of a [unimodal formula](../../kripke-semantics/formula.md) $\varphi$, whether there is a [Kripke model](../../kripke-semantics/kripke-model.md) $(W, R, V)$ with $W$ finite and nonempty and $(W, R)$ [satisfying](../../standard-translation-of-modal-logic/frame-models.md) $\Gamma$ in which $\varphi$ [holds at every world](../../kripke-semantics/valid.md). Here $\Gamma$ is fixed and the formula $\varphi$ is the input. In the source this part rests on the [finite analogue of Fact 6](torus-tilings-and-finite-global-models-over-gamma.md), which it states without proof.

The page assumes that the propositional variables are $p_0, p_1, \ldots$, and that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source's claims beyond the statement above. Theorem 5 of Michaliszyn, Otop and Witkowski (p. 145) states that, over $\mathcal K_\Gamma$, modal logic has an undecidable global satisfiability problem and an undecidable finite global satisfiability problem. The page states the second part of Theorem 5; the first part is [global satisfiability over the frames satisfying Γ is undecidable](global-satisfiability-over-gamma-is-undecidable.md). For the finite part the source says, after the proof of Fact 6, that the finite case is similar, that one shows that $\mathcal D$ tiles $\mathbb Z_m \times \mathbb Z_m$ for some $m$ exactly when $\tau \wedge \lambda^{\mathcal D}$ has a finite $\mathcal K_\Gamma$-based model, and it refers to [17] (p. 146), together with Theorem 4(ii), which states that it is undecidable whether a given domino system tiles $\mathbb Z_m \times \mathbb Z_m$ for some $m \in \mathbb N$ (p. 144). Its reference [17], Michaliszyn and Otop, notes that its two proofs carry over to the finite satisfiability problem over $\mathcal K_\Gamma$ (authors' copy, p. 9). Neither source proves the finite case for $\Gamma$. The source fixes neither the propositional variables nor a coding of formulas; the page adds the assumption on the variables and the coding.

## Depends on

- [The degree-guarded grid sentence Γ](degree-guarded-grid-sentence.md)
- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)
- [Finite Global Satisfiable](../../standard-translation-of-modal-logic/finite-global-satisfiable.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Frame Models](../../standard-translation-of-modal-logic/frame-models.md)
- [Global validity in a Kripke model](../../kripke-semantics/valid.md)
- [Modal formulas](../../kripke-semantics/formula.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A domino system tiles some square torus exactly when τ and its domino formula are finitely globally satisfiable over Γ](torus-tilings-and-finite-global-models-over-gamma.md)
- [The square-torus domino problem is undecidable](../elementary-modal-logics/square-torus-domino-problem-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, "Satisfiability vs. Finite Satisfiability in Elementary Modal Logics", in *Proceedings of the Third International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 141–154, <https://doi.org/10.4204/EPTCS.96.11>; read in the published version, which arXiv:1210.2481v1 reproduces with the same page numbers: Section 2, p. 144, the problem global $\mathcal K_\Phi$-FINSAT; Section 2.1, p. 144, Theorem 4(ii); Section 3, p. 145, Theorem 5, and p. 146, the finite case.
- J. Michaliszyn and J. Otop, "Decidable Elementary Modal Logics", in *2012 27th Annual IEEE Symposium on Logic in Computer Science (LICS 2012)*, IEEE, 2012, pp. 491–500, <https://doi.org/10.1109/LICS.2012.59>; read in the authors' copy (10 unnumbered pages): Section VIII, p. 9 of that copy, the remark on finite satisfiability.
