# Soundness and completeness of public announcement logic

Fix a nonempty set of propositional letters and a finite nonempty set of agents of size $n$. Use the [PAL source grammar](pal-formulas.md#source-grammar): negation and conjunction are primitive, implication and falsity are abbreviations, and there is no common-knowledge constructor.

In an epistemic model $M=(W,R,V)$ with a nonempty world set and arbitrary accessibility relations $R_a$, letters are interpreted by $V$, negation and conjunction classically, and $K_a G$ holds at $w$ when $G$ holds at every $R_a$-successor of $w$. For announcements, $M,w\models[F!]G$ holds exactly when $M,w\not\models F$ or $M[F!],w\models G$. The worlds of $M[F!]$ are $\{v\in W : M,v\models F\}$, and each $R_a$ and the valuation are restricted to those worlds. The restricted model is used only at worlds satisfying $F$, so it is nonempty whenever it is used.

For every formula $G$ of this language, $\mathrm{PAL}\vdash G$ in the [public announcement calculus over multi-agent K](pal-derivable.md) if and only if $M,w\models G$ for every such $M$ and every $w\in W$.

## Depends on

- [Epistemic models](../model.md)
- [PAL source grammar](pal-formulas.md#source-grammar)
- [Theorems of public announcement logic](pal-derivable.md)

## Proof depends on

- [Soundness and completeness of multi-agent K](soundness-and-completeness-of-multi-agent-k.md)

## Expansion

State the PAL Reduction Theorem for this calculus: every formula is PAL-provably equivalent to an announcement-free formula. Link that theorem under `## Proof depends on`.

## Sources

- A. Baltag and B. Renne, "Dynamic Epistemic Logic", *Stanford Encyclopedia of Philosophy*, [§2.1](https://plato.stanford.edu/entries/dynamic-epistemic/#PublAnnoLogi): the announcement semantics, PAL Reduction Theorem, and PAL Soundness and Completeness; [Appendix A, “Kripke model”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-A-kripke.html#Def-Kripke) for the nonempty model and the source's Boolean conventions; [Appendix E, §1, “Schematic validity”](https://plato.stanford.edu/entries/dynamic-epistemic/appendix-E-PAL.html#Pub-Tautology) for the admissible Equivalence Substitution Rule, credited there to van Ditmarsch, van der Hoek and Kooi (2007).
- The Open Logic Project, *The Open Logic Text*, complete build, release 17052d6 (2026-11-30), §57.3, Definition 57.4, p. 802 (models), and §§57.7–57.8, Definition 57.11, pp. 807–808 (the language and satisfaction clause for announcements), <https://builds.openlogicproject.org/open-logic-complete.pdf>. The announcement clauses also appear in release 2e19d09: [language](https://github.com/OpenLogicProject/OpenLogic/blob/2e19d09/content/applied-modal-logic/epistemic-logic/public-announcement-logic-lang.tex) and [semantics](https://github.com/OpenLogicProject/OpenLogic/blob/2e19d09/content/applied-modal-logic/epistemic-logic/public-announcement-logic-semantics.tex).
