# Kripke completeness of intuitionistic propositional logic with truth constant

Over a countably infinite set of propositional letters, every sequent that is valid in all Kripke structures for intuitionistic propositional logic with truth constant is derivable in $\mathrm{NJ}_0$.

Let $L$ be a countably infinite set of propositional letters. For every finite multiset $\Gamma$ of formulas and every formula $\varphi$ of [intuitionistic propositional logic with truth constant](natural-deduction-for-intuitionistic-propositional-logic-with-top.md) over $L$, if $\Gamma \models \varphi$ in all [Kripke structures](kripke-models-for-intuitionistic-propositional-logic-with-top.md) over $L$, then $\Gamma \vdash_{\mathrm{NJ}_0} \varphi$.

## Depends on

- [Natural deduction for intuitionistic propositional logic with truth constant](natural-deduction-for-intuitionistic-propositional-logic-with-top.md)
- [Kripke models for intuitionistic propositional logic with truth constant](kripke-models-for-intuitionistic-propositional-logic-with-top.md)

## Proof depends on

None.

## Sources

- D. Baelde, *Intuitionistic Propositional Logic*, lecture notes, ENS Paris-Saclay, L3, 2018–2019, <http://lsv.ens-paris-saclay.fr/~baelde/1819/logique/nj0.pdf>: Section 4, Theorem 4.7 (p. 6), stated there for a language that also has a primitive negation with rules ($\neg_I$) and ($\neg_E$); the statement here reads $\neg\varphi$ as $\varphi \to \bot$, as the remark after Definition 1.1 (p. 1) allows, under the countably infinite propositional variable assumption stated at the start of Section 4 (p. 4).
