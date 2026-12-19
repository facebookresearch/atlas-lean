# Hilbert-style Heyting arithmetic

Over the language of [Heyting arithmetic](../heyting-arithmetic.md) (first-order arithmetic with $0$, $S$, $+$, $\cdot$, $=$, and a function symbol for every primitive recursive function, with formulas built from $\bot$ and equations $s = t$ using $\to$, $\wedge$, $\vee$, $\forall$ and $\exists$, identified up to renaming of bound variables, and capture-avoiding substitution $\varphi[x := t]$), *Hilbert-style Heyting arithmetic* $\mathrm{HA}_H$ is the proof system with the following axioms and inference rules.

**Logical axiom schemes** (all formulas of the following forms, for arbitrary formulas $A, B, C$, variables $x$, and terms $t$):

1. $A \to (B \to A)$;
2. $(A \to (B \to C)) \to ((A \to B) \to (A \to C))$;
3. $A \wedge B \to A$ and $A \wedge B \to B$;
4. $A \to (B \to A \wedge B)$;
5. $A \to A \vee B$ and $B \to A \vee B$;
6. $(A \to C) \to ((B \to C) \to (A \vee B \to C))$;
7. $\bot \to A$;
8. $\forall x\, A \to A[x := t]$;
9. $A[x := t] \to \exists x\, A$;
10. $B \to \forall x\, B$, where $x$ is not free in $B$;
11. $\exists x\, B \to B$, where $x$ is not free in $B$;
12. $\forall x\, (A \to B) \to (\exists x\, A \to \exists x\, B)$;
13. $\forall x\, (A \to B) \to (\forall x\, A \to \forall x\, B)$.

**Non-logical axioms of HA:** the equality axioms $t = t$ and $s = t \wedge A[x := s] \to A[x := t]$ (for all terms $s, t$, variables $x$ and formulas $A$), the axioms of [Peano arithmetic](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md) together with the induction axiom scheme $A[x := 0] \wedge \forall x\, (A \to A[x := Sx]) \to \forall x\, A$ for every formula $A$ of the language of HA (possibly with free parameters), and the defining equations of all primitive recursive function symbols.

**Derivability.** For a set $\Gamma$ of formulas and a formula $\varphi$, a *formal proof of $\varphi$ from $\Gamma$ in $\mathrm{HA}_H$* is a finite sequence $\psi_1, \dots, \psi_n$ ($n \ge 1$) of formulas such that $\psi_n = \varphi$ and for every $1 \le i \le n$ one of the following holds:

- $\psi_i$ is a logical or non-logical axiom;
- $\psi_i \in \Gamma$;
- *(modus ponens)* there exist $j, \ell < i$ such that $\psi_j = (\psi_\ell \to \psi_i)$;
- *(generalization)* there exist $j < i$ and a variable $x$ not free in any formula of $\Gamma$ such that $\psi_i = \forall x\, \psi_j$.

Write $\Gamma \vdash_H \varphi$ when such a formal proof exists, and $\mathrm{HA}_H \vdash \varphi$ for $\emptyset \vdash_H \varphi$.

## Remarks

This combines the full propositional intuitionistic axiom schemes (1)–(7) of van den Berg (Handout 3, Sections 1–2, pp. 1–3; cf. Sørensen and Urzyczyn, Section 5.3, p. 81, and Remark 5.3.7, p. 82) with the six quantifier axiom schemes (8)–(13), modus ponens and restricted generalization of Sørensen and Urzyczyn (Section 9.3, Definition 9.3.3, pp. 148–149) and the non-logical axioms of [Heyting arithmetic](../heyting-arithmetic.md) (Sørensen and Urzyczyn, Sections 11.2 and 11.4, pp. 170 and 174; Moschovakis, Section 3). The induction axiom scheme is written in the conjunctive form of Troelstra (Section 7.1, p. 585) and Moschovakis (Section 3), rather than the premise-swapped curried form $\forall x\, (A \to A[x := Sx]) \to (A[x := 0] \to \forall x\, A)$ of Sørensen and Urzyczyn (Section 11.2, p. 170).

## Depends on

- [Heyting arithmetic](../heyting-arithmetic.md)
- [Peano arithmetic](../../../first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md)

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), read in the notes dated May 1998: Section 5.3, Definition 5.3.1, p. 81, and Remark 5.3.7, p. 82; Section 9.3, Definition 9.3.3 and Warning 9.3.4, pp. 148–149 (quantifier axiom schemes, modus ponens and generalization); Section 11.2, p. 170; Section 11.4, p. 174; Section 11.5, p. 178 (Hilbert-type formulation of HA).
- B. van den Berg, *Proof Theory 2015/2016*, Handout 3 (Chapter 3, Hilbert-style proof calculus), lecture notes, University of Amsterdam, Fall 2015, <https://staff.fnwi.uva.nl/b.vandenberg3/Onderwijs/Proof_Theory_2015/handout_3.pdf>: Sections 1–2, pp. 1–3 (the nine intuitionistic propositional axiom schemes and modus ponens).
- J. Moschovakis, *Intuitionistic Logic*, The Stanford Encyclopedia of Philosophy, substantive revision 16 December 2022, <https://plato.stanford.edu/entries/logic-intuitionistic/>: Sections 2.1 and 3 (Hilbert-style intuitionistic predicate logic and the axioms of HA).
- A. S. Troelstra, "Kleene's Realizability (for Cor Baayen)", in K. R. Apt, A. Schrijver and N. M. Temme (eds.), *From Universal Morphisms to Megabytes: A Baayen Space Odyssey*, Stichting Mathematisch Centrum, Amsterdam, 1994, ISBN 978-90-6196-450-6, pp. 577–592, <https://ir.cwi.nl/pub/13500/13500D.pdf>: Section 7.1, p. 585 (conjunctive form of the induction axiom scheme).
