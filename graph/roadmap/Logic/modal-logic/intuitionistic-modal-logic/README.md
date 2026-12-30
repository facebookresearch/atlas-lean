# Intuitionistic modal logics CK and IK

Constructive K (CK) and Intuitionistic K (IK) extend [intuitionistic propositional logic](../../propositional-logic/intuitionistic-many-valued-and-substructural-logics/intuitionistic-propositional-logic/natural-deduction-for-intuitionistic-propositional-logic.md) with primitive necessity $\Box$ and possibility $\Diamond$. They differ in the axioms for possibility and its interaction with necessity. Their models have an intuitionistic information order as well as a modal accessibility relation; the [classical pointwise semantics](../kripke-semantics/satisfies.md) does not interpret these logics. Even formulas without $\Diamond$ can distinguish extensions of CK.

## Syntax and proof systems

- [Intuitionistic modal formulas](formula.md)
- [Hilbert derivability in CK and its axiom extensions](ck-derivability.md)
- [Hilbert derivability in IK](ik-derivability.md)
- [The box-only Hilbert system](ck-box-derivability.md)
- [Derivability from hypotheses in the box-only system](ck-box-derivability-from-hypotheses.md)

## Birelational semantics

- [CK birelational models](ck-birelational-model.md)
- [IK birelational models](ik-birelational-model.md)
- [Frame correspondence for diamond and falsity](n-diamond-correspondence.md)
- [Frame correspondence for diamond and disjunction](c-diamond-correspondence.md)
- [Frame correspondence for the Fischer Servi interaction axiom](i-diamond-box-correspondence.md)
- [Soundness and strong completeness of CK](ck-soundness-and-completeness.md)
- [Soundness and strong completeness of the CK axiom extensions](ck-extension-soundness-and-completeness.md)
- [Soundness and completeness of IK](ik-soundness-and-completeness.md)

## Cut-free proofs in CK

- [Cut-free derivations in LCK](lck-derivations.md)
- [Soundness and completeness of LCK for CK theorems](lck-ck-equivalence.md)
- [Diamond-freeness in cut-free LCK derivations](lck-subformula.md)
- [Diamond-free LCK inferences in the box-only system](lck-box-steps.md)

## Box-only theorems

- [Deduction theorem for the box-only system](ck-box-deduction-theorem.md)
- [The box-only system is closed under the intuitionistic sequent rules](ck-box-sequent-rules.md)
- [Boxing the hypotheses and the conclusion in the box-only system](ck-box-boxed-hypotheses.md)
- [Conservativity of CK over the box-only system](ck-box-conservativity.md)
- [Conservativity over the box-only system](box-fragment-conservativity.md)

## Other characterizations of IK

IK is also characterized by Fischer Servi's translation into classical bimodal logic with K and S4 modalities, and by the standard translation into [intuitionistic first-order logic](../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md). These are translations into other logics, not a pointwise interpretation of the original language.

## Sources

- J. de Groot, I. Shillito and R. Clouston, [*Semantical Analysis of Intuitionistic Modal Logics between CK and IK*](https://doi.org/10.1109/LICS65433.2025.00020), LICS 2025, pp. 169–182. Originally posted in 2024 as [arXiv:2408.00262](https://arxiv.org/abs/2408.00262). The abstract and §I (PDF pp. 1–2 of [v3](https://arxiv.org/pdf/2408.00262v3)) describe the scope and the two translations.
- A. K. Simpson, [*The Proof Theory and Semantics of Intuitionistic Modal Logic*](https://www.cs.cmu.edu/afs/cs.cmu.edu/Web/People/fp/courses/15816-s10/papers/Simpson94.pdf), PhD thesis, University of Edinburgh, 1994, §3.4, printed pp. 59–61, equation (3.6), on the standard translation.
