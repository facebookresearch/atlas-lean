# Deduction theorem for Hilbert-style Heyting arithmetic

Let $\Gamma$ be a finite set of formulas and let $\varphi$ and $\psi$ be formulas of the language of [Heyting arithmetic](../heyting-arithmetic.md). Then, in [Hilbert-style Heyting arithmetic](hilbert-style-heyting-arithmetic.md),

$$\Gamma, \varphi \vdash_H \psi \iff \Gamma \vdash_H \varphi \to \psi,$$

where $\Gamma, \varphi$ denotes $\Gamma \cup \{\varphi\}$.

## Remarks

The side condition on generalization in Definition 9.3.3 of Sørensen and Urzyczyn (that generalization on $x$ in a derivation from $\Gamma, \varphi$ requires $x$ not free in $\Gamma$ or $\varphi$) ensures that the deduction theorem holds for arbitrary formulas $\varphi$, including formulas with free variables (Warning 9.3.4 and Lemma 9.3.5, p. 149; compare Moschovakis, Section 2.2, where free variables of $\varphi$ are held constant). Sørensen and Urzyczyn state Lemma 9.3.5 for arbitrary sets $\Gamma$; the page restricts to finite sets $\Gamma$ because the generalization rule of [Hilbert-style Heyting arithmetic](hilbert-style-heyting-arithmetic.md) checks $x \notin \mathrm{FV}(\Gamma)$ against every formula of $\Gamma$ (so finiteness of $\Gamma$ leaves infinitely many fresh variables outside $\mathrm{FV}(\Gamma \cup \{\varphi\})$ for weakening in the right-to-left direction, and matches the finite contexts of [Equivalence of Hilbert-style and natural deduction Heyting arithmetic](equivalence-of-hilbert-style-and-natural-deduction-heyting-arithmetic.md)). Sørensen and Urzyczyn state this for intuitionistic first-order logic (Section 9.3, p. 149); adding the non-logical axioms of Heyting arithmetic as axioms of both systems is derived here.

## Depends on

- [Heyting arithmetic](../heyting-arithmetic.md)
- [Hilbert-style Heyting arithmetic](hilbert-style-heyting-arithmetic.md)

## Proof depends on

None.

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), read in the notes dated May 1998: Section 5.3, Proposition 5.3.4, p. 82 (propositional deduction theorem); Section 9.3, Warning 9.3.4 and Lemma 9.3.5, p. 149 (first-order deduction theorem).
- B. van den Berg, *Proof Theory 2015/2016*, Handout 3 (Chapter 3, Hilbert-style proof calculus), lecture notes, University of Amsterdam, Fall 2015, <https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Proof_Theory_2015/handout_3.pdf>: Lemmas 1.1–1.2 and Theorem 1.3, p. 2, and Section 2, p. 3 (weakening, $\vdash_H \varphi \to \varphi$, and the deduction theorem for intuitionistic propositional logic).
- J. Moschovakis, *Intuitionistic Logic*, The Stanford Encyclopedia of Philosophy, substantive revision 16 December 2022, <https://plato.stanford.edu/entries/logic-intuitionistic/>: Section 2.2 (the deduction theorem holding free variables of the discharged assumption constant).
