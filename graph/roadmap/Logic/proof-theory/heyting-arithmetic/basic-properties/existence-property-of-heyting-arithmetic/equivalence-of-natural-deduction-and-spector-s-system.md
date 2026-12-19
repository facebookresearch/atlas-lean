# Equivalence of natural deduction and Spector's Hilbert-type system

Let $L$ be a first-order language. For every set $\Gamma$ of assumption formulas of $L$ (possibly empty) and every formula $A$ of $L$, derivability from $\Gamma$ in [natural deduction for intuitionistic first-order logic](../../../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md) coincides with derivability from $\Gamma$ (with no non-logical axioms) in [Spector's Hilbert-type system for intuitionistic predicate logic](spector-s-hilbert-system-for-intuitionistic-predicate-logic.md):

$$\Gamma \vdash_N A \iff \Gamma \vdash_S A.$$

## Remarks

The source's claims beyond the statement above. Remark 1.1.12 (p. 13) states that the equivalence proof remains valid when additional non-logical axioms are added to the systems, where in the natural deduction system such axioms may appear as top formulas and are not counted as assumptions.

## Depends on

- [Natural deduction for intuitionistic first-order logic](../../../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md)
- [Spector's Hilbert-type system for intuitionistic predicate logic](spector-s-hilbert-system-for-intuitionistic-predicate-logic.md)

## Proof depends on

- [Deduction theorem for Spector's Hilbert-type system](deduction-theorem-for-spector-s-system.md)

## Sources

- A. S. Troelstra (ed.), *Metamathematical Investigation of Intuitionistic Arithmetic and Analysis*, second, corrected edition, ILLC Prepublication Series X-93-05, Institute for Logic, Language and Computation, University of Amsterdam, June 1993, <https://eprints.illc.uva.nl/id/eprint/622/1/X-1993-05.text.pdf>: Chapter I, §1, 1.1.7, pp. 6–8 (natural deduction), Theorem 1.1.11, pp. 12–13 (equivalence with Spector's system), and Remark 1.1.12, p. 13 (addition of non-logical axioms).
