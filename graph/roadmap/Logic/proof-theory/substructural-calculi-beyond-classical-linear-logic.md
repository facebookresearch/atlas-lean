# Substructural sequent calculi beyond classical linear logic

This node covers sequent calculi that restrict Gentzen's structural rules (weakening, contraction
and exchange) other than full classical linear logic, whose cut elimination is a separate topic
([cut elimination for classical linear logic](cut-elimination-for-classical-linear-logic/README.md)),
together with phase semantics. Affine logic does not accept contraction; relevant logics reject
weakening; in the Lambek calculus neither contraction nor exchange is available, so the number and
the order of premises matter. Girard's phase semantics interprets a
formula of linear logic by a set of contexts with closure properties and gives a semantics of
provability for linear logic.

## Expansion

The [two-sided propositional MALL calculus](mall-sequent-calculus.md) and the [two-sided propositional linear affine calculus](linear-affine-sequent-calculus.md) fix their respective formulas, multiset contexts, and inference rules.

- Specify the Lambek calculus, including its formulas, ordered antecedents, empty-antecedent convention, and rules. Give its cut-elimination theorem separately.
- Give a cut-elimination theorem for the stated affine calculus, or specify precisely which affine presentation the proof uses.
- Define phase spaces and their closure operation. Give separate soundness and completeness results for MALL and for full linear logic with exponentials. For each fragment, fix the source, formulas, contexts, sequent rules, formula interpretation, and notion of validity.
- Specify the intuitionistic linear calculus, including its formulas, antecedent contexts, succedent restriction, and rules, and give its cut-elimination theorem separately.
- Reuse the existing undecidability results for the [Lambek calculus with a relevant modality](../propositional-logic/intuitionistic-many-valued-and-substructural-logics/undecidable-substructural-calculi/relevant-lambek-undecidability/undecidability.md) and a [fixed Buszkowski extension](../propositional-logic/intuitionistic-many-valued-and-substructural-logics/undecidable-substructural-calculi/relevant-lambek-undecidability/fixed-extension-undecidability.md). State any additional decision or complexity result on its own page, with an exact calculus, decision problem, and source.

Bunched implications are outside this node and require separate sources. A result for classical linear logic does not establish its counterpart for another calculus without a proof of the transfer.

## Depends on

- [The two-sided propositional linear affine sequent calculus](linear-affine-sequent-calculus.md)

## Proof depends on

- [The Lambek calculus with a relevant modality is undecidable](../propositional-logic/intuitionistic-many-valued-and-substructural-logics/undecidable-substructural-calculi/relevant-lambek-undecidability/undecidability.md)
- [A fixed Buszkowski rule extension has undecidable derivability](../propositional-logic/intuitionistic-many-valued-and-substructural-logics/undecidable-substructural-calculi/relevant-lambek-undecidability/fixed-extension-undecidability.md)

## Sources

- R. Di Cosmo and D. Miller, *Linear logic*, Stanford Encyclopedia of Philosophy, substantive revision
  16 September 2023, §1.1, §3.1 and §6.2. <https://plato.stanford.edu/entries/logic-linear/>
- G. Restall, *Substructural logics*, Stanford Encyclopedia of Philosophy, substantive revision
  15 August 2024, §2. <https://plato.stanford.edu/entries/logic-substructural/>
