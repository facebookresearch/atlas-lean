# Finite global satisfiability over Γ₂ is undecidable

**Corollary (Michaliszyn, Otop and Witkowski).** The finite global satisfiability problem $\mathcal K_{\Gamma_2}$-FINSAT for unimodal formulas is undecidable, with the universal frame sentence $\Gamma_2$ fixed.

## Depends on

- [The universal frame sentence Γ₂](gamma-two-frame-condition.md)
- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The square-torus domino problem is undecidable](square-torus-domino-problem-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Proof sketch

A computable many-one reduction from the square-torus domino problem to $\mathcal K_{\Gamma_2}$-FINSAT would transfer undecidability to $\mathcal K_{\Gamma_2}$-FINSAT.

## Expansion

The remaining proof prerequisite is the finite-model reduction from the square-torus domino problem to $\mathcal K_{\Gamma_2}$-FINSAT along the approach of §5.2 (Lemma 9, pp. 150–152, and Corollary 10, p. 152). An expansion gives a computable map from encoded finite domino systems to unimodal formulas and proves that its output is globally satisfiable on a nonempty finite frame satisfying $\Gamma_2$ if and only if the input system tiles some square torus.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>: §5.2, Corollary 10 (p. 152), using Lemma 9 (pp. 150–152) and Theorem 4(ii) (§2.1, p. 144).
