# Natural deduction for classical first-order logic

Fix a first-order signature $L$, with function symbols and relation symbols (either set may be empty), and take its $L$-terms, $L$-formulas, capture-avoiding substitution $\varphi[x := t]$ and contexts as in [natural deduction for intuitionistic first-order logic](../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md): formulas are built from $\bot$ and the atomic formulas $r(t_1, \dots, t_l)$, for an $l$-ary relation symbol $r$ of $L$ (including $l = 0$) and $L$-terms $t_1, \dots, t_l$ (with no built-in equality), using the primitive connectives and quantifiers $\to$, $\wedge$, $\vee$, $\forall x$ and $\exists x$, and are identified up to renaming of bound variables. Write $\neg \varphi$ as an abbreviation for $\varphi \to \bot$, and $\varphi \leftrightarrow \psi$ as an abbreviation for $(\varphi \to \psi) \wedge (\psi \to \varphi)$.

A *context* $\Gamma$ is a finite set of $L$-formulas, and $\Gamma, \varphi$ denotes $\Gamma \cup \{\varphi\}$. Derivability $\Gamma \vdash_c \varphi$ in classical first-order logic (CQC) is the least relation on pairs $(\Gamma, \varphi)$ of a finite context $\Gamma$ and an $L$-formula $\varphi$ closed under the twelve rules of [natural deduction for intuitionistic first-order logic](../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md) together with the rule of reductio ad absurdum:

13. (RAA) from $\Gamma, \neg \varphi \vdash_c \bot$ infer $\Gamma \vdash_c \varphi$.

For an arbitrary (possibly infinite) set $\Gamma$ of $L$-formulas, $\Gamma \vdash_c \varphi$ means that $\Gamma_0 \vdash_c \varphi$ for some finite subset $\Gamma_0 \subseteq \Gamma$. Write $\vdash_c \varphi$ for $\emptyset \vdash_c \varphi$, and write $\Gamma \vdash_i \varphi$ for derivability in [natural deduction for intuitionistic first-order logic](../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md).

## Depends on

- [Natural deduction for intuitionistic first-order logic](../../first-order-logic/intuitionistic-first-order-logic/natural-deduction-for-intuitionistic-first-order-logic.md)

## Proof depends on

None.

## Sources

- N. Bezhanishvili and D. de Jongh, *Intuitionistic Logic*, lecture notes, ILLC Prepublication Series PP-2006-25, Institute for Logic, Language and Computation, Universiteit van Amsterdam, 2006, <https://eprints.illc.uva.nl/id/eprint/200/1/PP-2006-25.text.pdf>, §2, pp. 4–5 (natural deduction for intuitionistic predicate logic with $\neg\varphi$ defined as $\varphi \to \bot$, and classical predicate logic obtained by adding reductio ad absurdum).
- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998 (published as *Studies in Logic and the Foundations of Mathematics* 149, Elsevier, 2006 (not read; unverified)), <https://port70.net/~nsz/articles/other/sorensen_urzyczyn_curry_howard_lecture_1999.pdf>, §§8.1–8.2, Definition 8.1.2, Remark 8.1.5 and Definition 8.2.1, pp. 128–131 (classical propositional natural deduction via the rule from $\Gamma, \varphi \to \bot \vdash \bot$ to $\Gamma \vdash \varphi$), and §9.3, p. 147 (first-order quantifier rules).
- J. Avigad, *Logic and Computation*, lecture notes, Carnegie Mellon University, January 2002, <https://www.andrew.cmu.edu/user/avigad/Teaching/landc_notes.pdf>, §8.5, pp. 109–110 (intuitionistic first-order logic as classical natural deduction without RAA).
- J. Moschovakis, *Intuitionistic Logic*, *The Stanford Encyclopedia of Philosophy* (Summer 2024 Edition), E. N. Zalta and U. Nodelman (eds.), <https://plato.stanford.edu/archives/sum2024/entries/logic-intuitionistic/> (substantive revision 16 December 2022), §§2.1–2.2 (classical predicate logic from intuitionistic predicate logic via double-negation elimination).
