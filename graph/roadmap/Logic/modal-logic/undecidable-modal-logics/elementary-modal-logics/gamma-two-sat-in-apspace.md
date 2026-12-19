# Global satisfiability over Γ₂ is in APSPACE

Let $\Gamma_2$ be the [universal frame sentence Γ₂](gamma-two-frame-condition.md). The [global satisfiability problem](../global-satisfiability-over-elementary-frames.md) $\mathcal K_{\Gamma_2}$-SAT for unimodal formulas, allowing infinite as well as finite nonempty models and with $\Gamma_2$ fixed, belongs to [alternating polynomial space](../../../../TheoryOfComputation/complexity-classes/alternating-turing-machines/alternating-space-classes.md) $\mathrm{APSpace}$.

## Remarks

The source's claims beyond the statement above. At the end of the proof of Lemma 11 (§5.3, p. 153), Michaliszyn, Otop and Witkowski also claim that this $\mathrm{APSpace}$ upper bound is tight and omit the lower-bound proof.

## Depends on

- [The universal frame sentence Γ₂](gamma-two-frame-condition.md)
- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)
- [Alternating space complexity classes ASpace and APSpace](../../../../TheoryOfComputation/complexity-classes/alternating-turing-machines/alternating-space-classes.md)

## Proof depends on

- [Quasi-tree model property over Γ₂](gamma-two-quasi-tree-model-property.md)
- [Subformula type of a world](unimodal-subformula-type.md)
- [Positive modal successor checks in the quasi-tree search](quasi-tree-modal-successor-checks.md)
- [Repetition bound for subformula subsets](subformula-type-repeat-bound.md)

## Expansion

Specify the full alternating acceptance test from a settling source. Give the admissibility conditions for the root and recursive type guesses, including Boolean consistency, truth of the input formula at each world, and the treatment of negative modal subformulas (either by reduction to negation normal form or by dual negative successor checks). Explain how the guessed successors determine the underlying tree and its ramified worlds, and what bounded summary of inherited modal obligations from ramified ancestors is carried forward. State the universal branching rule over the guessed successors, including the case of no successors, and the counter-based stopping rule. Prove soundness and completeness for quasi-tree models satisfying $\Gamma_2$: the bound for repetition of a type does not by itself justify reuse, so give a reuse criterion that accounts for inherited ramified-ancestor obligations and justify the cutoff for that criterion. Establish the polynomial space bound for the full test, including an explicit binary encoding of unimodal formulas.

Lead: J. Michaliszyn, J. Otop and P. Witkowski, *Satisfiability versus Finite Satisfiability in Elementary Modal Logics*, *Fundamenta Informaticae* 163(2), 2018, pp. 165–188, <https://doi.org/10.3233/FI-2018-1736> (not read; unverified).

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>; read in arXiv:1210.2481v1, <https://arxiv.org/abs/1210.2481v1>, with the same pagination: §2 (pp. 143–144, Kripke semantics, types, and global $\mathcal K_\Phi$-SAT), §5.3 (pp. 152–153, Lemma 11 and its proof establishing membership in $\mathrm{APSPACE}$).
