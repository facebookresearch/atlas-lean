# Completeness undecidability

Holliday and Litak use the fusion method of Thomason and Kracht–Wolter to study whether modal logics are complete for Boolean algebras with completely additive operators. The related [undecidability of Kripke completeness](../kripke-completeness-undecidability/README.md) concerns a different semantics: Kripke frames correspond to complex algebras that are lattice-complete and atomic as well as completely additive.

## Normal logics and fusions

- [Normal polymodal logic](normal-polymodal-logic.md)
- [Fusion of normal modal logics](fusion-of-normal-modal-logics.md)
- [Axioms for a fusion of normal modal logics](axioms-for-a-fusion.md)
- [Conservativity of the fusion of two consistent modal logics](conservativity-of-a-fusion.md)
- [A finitely nontrivial property of normal modal logics](finitely-nontrivial-property.md)
- [Expanding a general frame by universal relations](general-frame-expansion.md)
- [Adding unused modalities is conservative](adding-unused-modalities-is-conservative.md)
- [A consistent logic adds no theorems in an independent signature](conservative-extension-by-fusion.md)
- [Consistency of finitely axiomatized polymodal logics is undecidable](consistency-of-finitely-axiomatized-logics.md)

## Completeness for algebras

- [Boolean algebra with unary modal operators](boolean-algebra-with-unary-operators.md)
- [Modal validity in a Boolean algebra with operators](bao-validity.md)
- [Completely additive Boolean algebra with operators](completely-additive-bao.md)
- [Completeness with respect to a class of modal algebras](bao-completeness.md)
- [Every normal polymodal logic is complete with respect to Boolean algebras with operators](normal-polymodal-logics-are-algebraically-complete.md)
- [Modal reduct of a Boolean algebra with operators](modal-reduct.md)
- [Complete additivity is preserved by modal reducts](v-bao-modal-reduct.md)
- [Van Benthem’s logic](van-benthem-logic.md)
- [The logic of the van Benthem frame](van-benthem-frame-logic.md)
- [Logics between vB and ID are incomplete for completely additive algebras](van-benthem-interval-v-incomplete.md)
- [Logics between vB and ID are 𝒱-incomplete: the steps](van-benthem-interval-v-incomplete-proof/README.md)
- [Complete-additivity completeness is finitely nontrivial](v-completeness-finitely-nontrivial.md)

## Undecidability and consequence

### The fusion reduction

- [An inconsistent factor makes the fusion inconsistent](fusion-with-an-inconsistent-factor.md)
- [Fusion with a consistent factor preserves 𝒱-incompleteness](v-incompleteness-with-a-consistent-factor.md)
- [Completeness for completely additive algebras is undecidable](v-completeness-undecidable.md)

### Consequence over completely additive algebras

- [Complete additivity of modal operators is first-order definable](v-bao-first-order.md)
- [Complete additivity is first-order definable: the steps](v-bao-first-order-proof/README.md)
- [Consequence over completely additive algebras: theorem and proof steps](v-consequence-recursively-axiomatizable-proof/README.md)

## Unimodal simulation

Holliday and Litak’s Corollary 6.7 states:

> $\mathcal V$-completeness is undecidable for any class of normal unimodal logics containing the Thomason-simulation logic $\mathrm{Sim}(3)$

The corollary identifies $\mathrm{Sim}(3)$ with Kracht and Wolter’s $\mathrm{Sim}(3,1)$. Its proof sketch uses transfer of $\mathcal V$-completeness under the simulation; lattice completeness of the algebras is not needed.

By contrast with the recursive axiomatizability of $\mathcal V$-consequence, the source recalls that Kripke-frame consequence (equivalently, $\mathcal{CAV}$-consequence) is not recursively axiomatizable.

## Sources

- For the reduction above: Holliday and Litak (below), §2, p. 8 (axiom), §3, pp. 11–13 (algebraic validity and complete additivity), Theorem 5.2 and its proof, pp. 18–19 (the witness $\varphi$), and §6.2, pp. 26–27 (Theorem 6.4 and Corollaries 6.5–6.6). The argument here spells out the reduct step of Corollary 6.5 for a consistent partner, using Thomason’s division of the modalities.
- S. K. Thomason, [*Undecidability of the Completeness Problem of Modal Logic*](https://www.impan.pl/en/publishing-house/banach-center-publications/all/9/0/103528/undecidability-of-the-completeness-problem-of-modal-logic), *Banach Center Publications* 9 (1982), 341–345, Proposition, p. 342, Theorem (a), p. 343, and proof of Theorem (b), p. 344 (the two cases for Kripke completeness).
- Further background on the fusion method: Kracht and Wolter (below), §12, paragraph after Corollary 60, p. 44 (not read; unverified).

- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 487–535 (2019), <https://doi.org/10.1017/S1755020317000259>. Locators are to the authors’ copy dated June 15, 2019, <https://arxiv.org/abs/1809.07542v2>, §3, pp. 13–14 (the algebraic reading of Kripke completeness), and §6.2–6.3, pp. 26–28, especially Corollaries 6.7–6.8.
- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors’ copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>, §9, pp. 26–27 (the simulation and the interval with lower endpoint $\mathrm{Sim}(3,1)$).
- M. Kracht, *Tools and Techniques in Modal Logic*, Elsevier (1999), §6.8, cited for the simulation terminology by Holliday and Litak, Corollary 6.7.
