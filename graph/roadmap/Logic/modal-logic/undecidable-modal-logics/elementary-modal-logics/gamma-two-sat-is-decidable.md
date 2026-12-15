# Global satisfiability over Γ₂ is decidable

**Lemma (Michaliszyn, Otop and Witkowski).** The global satisfiability problem $\mathcal K_{\Gamma_2}$-SAT for unimodal formulas, allowing infinite as well as finite models and with $\Gamma_2$ fixed, is decidable.

## Depends on

- [The universal frame sentence Γ₂](gamma-two-frame-condition.md)
- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quasi-tree model property over Γ₂](gamma-two-quasi-tree-model-property.md)

## Expansion

The source describes an alternating polynomial-space test for a quasi-tree model. It guesses the current and successor types, recording which subformulas of the input hold. It checks successor obligations from the current world and box obligations inherited from ramified ancestors, branches universally over the guessed successors, and uses a counter to bound the search along each branch. An expansion states the acceptance test and its correctness, including the information needed to reuse a type after reaching the counter bound, and links the conversion from the alternating procedure to a decision procedure.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>: §2 (p. 144, types), §5.3 (pp. 152–153, Lemma 11 and its alternating algorithm).
