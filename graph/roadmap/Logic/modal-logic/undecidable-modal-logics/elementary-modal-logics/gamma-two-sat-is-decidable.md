# Global satisfiability over Γ₂ is decidable

**Lemma (Michaliszyn, Otop and Witkowski).** The global satisfiability problem $\mathcal K_{\Gamma_2}$-SAT for unimodal formulas, allowing infinite as well as finite models and with $\Gamma_2$ fixed, is decidable.

## Depends on

- [The universal frame sentence Γ₂](gamma-two-frame-condition.md)
- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Quasi-tree model property over Γ₂](gamma-two-quasi-tree-model-property.md)
- [Subformula type of a world](unimodal-subformula-type.md)
- [Positive modal successor checks in the quasi-tree search](quasi-tree-modal-successor-checks.md)
- [Repetition bound for subformula subsets](subformula-type-repeat-bound.md)

## Expansion

Specify the full alternating acceptance test. Give the admissibility conditions for the root and recursive type guesses, including Boolean consistency and truth of the input at each world. Explain how the guessed successors determine the underlying tree and its ramified worlds, and how inherited box obligations are carried forward. State the universal branching rule over the guessed successors, including the case of no successors, and the counter-based stopping rule. Prove soundness and completeness for quasi-tree models: the bound for repetition of a type does not by itself justify reuse, so give a reuse criterion that accounts for inherited box obligations and justify the cutoff for that criterion. Establish the polynomial space bound for the full test and link the conversion from alternating polynomial space to a decision procedure in the stated machine model.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>: §2 (p. 144, types), §5.3 (pp. 152–153, Lemma 11 and its alternating algorithm).
