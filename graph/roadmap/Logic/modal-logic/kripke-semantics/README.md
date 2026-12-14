# Kripke semantics

Read [modal formulas](formula.md), [models](kripke-model.md), [satisfaction](satisfies.md), and [global validity](valid.md) in that order. The language has atoms, falsity, implication and a unary box, with no variable binders. The arrow in $\Box p\to p$ builds a formula; the condition “if the box is true at $w$, then $p$ is true at $w$” is its truth condition, not a proof rule.

[Validity of axiom T on reflexive frames](valid-axiom-t.md) is one direction. The distinct **frame correspondence** fixes a frame $F=(W,R)$ and an atom $p$ in a nonempty atom set $A$. Then $R$ is reflexive if and only if, for **every** valuation $V:A\to\mathcal P(W)$ and **every** $w\in W$, $(W,R,V),w\models(\Box p\to p)$. For the reverse direction, fix $w$ and choose $V(p)=\{v\in W:Rwv\}$. The box is true at $w$ by construction. Validity forces $w\in V(p)$, precisely $Rww$. One fixed valuation does not license this choice. See the Open Logic Project's [*Frame Definability*](https://builds.openlogicproject.org/content/normal-modal-logic/frame-definability/frame-definability.pdf), revision 17052d6 (2026), Definitions frd.3–4, Theorems frd.1 and frd.6 (case T), and Corollary frd.8.

## Modal

- [Modal formulas](formula.md)

## Formula

- [Negation of modal formulas](neg.md)
- [The possibility operator](dia.md)
- [The truth constant](top.md)
- [Conjunction](and.md)
- [Disjunction of modal formulas](or.md)
- [Axiom K](axiom-k.md)
- [Axiom T](axiom-t.md)
- [Axiom 4](axiom-four.md)
- [Axiom D](axiom-d.md)
- [Axiom B](axiom-b.md)
- [Axiom 5](axiom-five.md)

## Modal

- [Kripke model](kripke-model.md)

## Kripke Model

- [Satisfaction in a Kripke model](satisfies.md)
- [Global validity in a Kripke model](valid.md)
- [Falsity is valid in no Kripke model](not-valid-bot.md)
- [Semantics of possibility](satisfies-dia.md)
- [Validity of axiom K on Kripke models](valid-axiom-k.md)
- [Axiom T is valid on reflexive Kripke models](valid-axiom-t.md)
- [Axiom 4 is valid on transitive Kripke models](valid-axiom-four.md)
- [Axiom D is valid on serial Kripke models](valid-axiom-d.md)
- [Axiom B is valid on symmetric Kripke models](valid-axiom-b.md)
- [Axiom 5 is valid on euclidean Kripke models](valid-axiom-five.md)

## Modal

- [Bounded morphism](bounded-morphism.md)

## Bounded Morphism

- [Extensionality for bounded morphisms](ext.md)
- [Identity bounded morphism](id.md)
- [Composition of bounded morphisms](comp.md)
- [Invariance of modal satisfaction under bounded morphisms](satisfies-iff.md)
- [Surjective bounded morphisms preserve and reflect validity](valid-iff-of-surjective.md)
- [Biconditional](iff.md)
- [Substitution of a formula for an atom](subst.md)
- [Truth depends only on the visible part of the valuation](satisfies-congr.md)
- [Semantic substitution lemma](satisfies-subst.md)
- [Kripke model with one atom reinterpreted](update-atom.md)
- [Goldblatt–Thomason theorem](goldblatt-thomason-theorem.md)
- [Ladner's complexity of the modal logics K, T and S4](ladner-modal-logic-pspace.md)
- [Fischer–Ladner and Pratt: PDL satisfiability is EXPTIME-complete](fischer-ladner-pdl-exptime.md)
- [Gödel–McKinsey–Tarski translation of intuitionistic logic into S4](mckinsey-tarski-godel-translation.md)
- [Bull's theorem on normal extensions of S4.3](bull-s43-finite-model-property.md)
