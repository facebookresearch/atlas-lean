# Equivalence of Hilbert-style and natural deduction Heyting arithmetic

For every finite set $\Gamma$ of formulas and every formula $\varphi$ of the language of [Heyting arithmetic](../heyting-arithmetic.md), $\Gamma \vdash \varphi$ in the natural deduction formulation of [Heyting arithmetic](../heyting-arithmetic.md) if and only if $\Gamma \vdash_H \varphi$ in [Hilbert-style Heyting arithmetic](hilbert-style-heyting-arithmetic.md). In particular, $\mathrm{HA} \vdash \varphi$ if and only if $\mathrm{HA}_H \vdash \varphi$.

## Remarks

The equivalence is stated for finite sets $\Gamma$ of assumptions, matching the finite contexts of natural deduction (Sørensen and Urzyczyn, Section 9.3, p. 147, and [natural deduction for intuitionistic first-order logic](../../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md)). Sørensen and Urzyczyn state Theorem 9.3.6 for every set $\Gamma$; the page states it for finite $\Gamma$ only. Sørensen and Urzyczyn state this for intuitionistic first-order logic (Section 9.3, p. 149); adding the non-logical axioms of Heyting arithmetic as axioms of both systems is derived here.

## Depends on

- [Heyting arithmetic](../heyting-arithmetic.md)
- [Hilbert-style Heyting arithmetic](hilbert-style-heyting-arithmetic.md)

## Proof depends on

- [Deduction theorem for Hilbert-style Heyting arithmetic](deduction-theorem-for-hilbert-style-heyting-arithmetic.md)

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), read in the notes dated May 1998: Section 5.3, Proposition 5.3.5, p. 82 (propositional equivalence); Section 9.3, Theorem 9.3.6, p. 149 (equivalence of natural deduction, sequent calculus and Hilbert-style proof system for intuitionistic first-order logic, stated without proof).
- B. van den Berg, *Proof Theory 2015/2016*, Handout 3 (Chapter 3, Hilbert-style proof calculus), lecture notes, University of Amsterdam, Fall 2015, <https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Proof_Theory_2015/handout_3.pdf>: Theorem 1.4, pp. 2–3, and Section 2, p. 3 (equivalence of Hilbert-style and natural deduction calculi for intuitionistic propositional logic).
- J. Moschovakis, *Intuitionistic Logic*, The Stanford Encyclopedia of Philosophy, substantive revision 16 December 2022, <https://plato.stanford.edu/entries/logic-intuitionistic/>: Section 2.2 (equivalence of Hilbert-style and natural deduction systems for intuitionistic predicate logic via the deduction theorem).
