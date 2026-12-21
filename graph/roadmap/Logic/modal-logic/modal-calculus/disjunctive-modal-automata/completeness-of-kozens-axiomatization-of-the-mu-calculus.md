# Walukiewicz: completeness of Kozen's axiomatization of the μ-calculus

Kozen's natural axiom system for the modal μ-calculus is complete, and the proof goes through disjunctive normal form.

Kozen's system consists of the axioms and rules of the minimal multimodal logic $\mathsf{K}$, the fixpoint axiom $\varphi(\mu X.\varphi(X)) \to \mu X.\varphi(X)$, and Park's fixpoint induction rule: from $\varphi(\psi) \to \psi$ infer $\mu X.\varphi(X) \to \psi$, whose soundness is [Park induction](../mu-induction.md). Their duals for greatest fixpoints are the axiom $\nu X.\varphi(X) \to \varphi(\nu X.\varphi(X))$ and the rule: from $\psi \to \varphi(\psi)$ infer $\psi \to \nu X.\varphi(X)$.

**Theorem (Walukiewicz).** Kozen's axiomatization is complete for the modal μ-calculus: every valid formula is provable.

Kozen proved completeness for the aconjunctive fragment, and completeness of the full system remained open for more than a decade. Walukiewicz's proof uses [automaton normal form](cover-modality-and-disjunctive-mu-formulas.md): it is comparatively direct to show, using tableaux, that a consistent formula in normal form has a model, and the hard part is to show that every closed formula is provably equivalent, inside the axiom system, to a formula in normal form, which is done with games on infinite tableaux. The proof thus internalizes the automata-theoretic satisfiability proof in the deductive system.

Valid principles such as $\mu X.\mu Y.\varphi(X, Y) \leftrightarrow \mu X.\varphi(X, X)$ and Niwiński's $\mu X.\nu Y.\varphi(X, Y) \to \nu Y.\mu X.\varphi(X, Y)$ are therefore provable, though their derivations from the axioms are far from obvious.

## Depends on


- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Satisfaction in the modal μ-calculus](../sat.md)
- [Kozen’s proof system for the modal μ-calculus](kozen-modal-mu-proof-system.md)

## Proof depends on


- [Every μ-calculus formula is equivalent to a disjunctive formula](disjunctive-normal-form-theorem-for-the-mu-calculus.md)
- [Satisfiability of disjunctive μ-calculus formulas reduces to fixpoint-free formulas](satisfiability-of-disjunctive-mu-formulas-is-linear.md)
- [Formulas of the modal μ-calculus](../mu-formula.md)
- [Satisfaction in the modal μ-calculus](../sat.md)
- [Consistency-preserving strengthening of a least-fixpoint unfolding](least-fixpoint-consistency-strengthening.md)

## Expansion

Two proof steps remain: show that every closed modal μ-calculus formula is provably equivalent in Kozen’s system to a formula in automaton normal form, and give the tableau construction of a model for each automaton-normal-form formula consistent in that system. The consistency-strengthening lemma supplies a step in the tableau argument, but not the model construction.

## Sources

- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007, 721–756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the authors' copy ([open copy](https://www.pure.ed.ac.uk/ws/files/16483207/Modal_Mu_Calculi.pdf)), whose numbering is cited here: Section 6 (Kozen's axiomatization, the aconjunctive fragment, Walukiewicz's completeness proof via automaton normal form and games on infinite tableaux, and the valid fixpoint principles).
