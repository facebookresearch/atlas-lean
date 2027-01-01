# Provability with new constants

Let $\mathcal L$ be a countable first-order language and $\mathcal L'$ the language $\mathcal L$ together with distinct new constant symbols $c_1,\dots,c_r$. Let $T$ be a set of $\mathcal L$-sentences and $\chi(x_1,\dots,x_r)$ an $\mathcal L$-formula whose free variables are among $x_1,\dots,x_r$. Then $T$ [proves](../../../first-order-logic/first-order-natural-deduction/provable.md) the $\mathcal L'$-sentence $\chi(c_1,\dots,c_r)$ in $\mathcal L'$ exactly when $T$ proves $\forall x_1\cdots\forall x_r\,\chi$ in $\mathcal L$.

## Depends on

- [Provability from a set of formulas](../../../first-order-logic/first-order-natural-deduction/provable.md): provability of a formula from a set of sentences.

## Proof depends on

- [Soundness and completeness of first-order natural deduction](../../../first-order-logic/g-del-s-completeness-theorem/provable-iff-models.md): soundness and completeness: provability from $T$ is truth in every model of $T$, in $\mathcal L$ and in $\mathcal L'$ alike.
- Adding finitely many constants keeps the language countable, as the cardinal of $\mathcal L'$ is that of $\mathcal L$ plus $r$ (Mathlib, `FirstOrder.Language.card_withConstants`), so completeness applies in $\mathcal L'$ too.
- An $\mathcal L'$-structure is an $\mathcal L$-structure with an interpretation of each $c_i$; conversely, every $\mathcal L$-structure $N$ and every tuple $(a_1,\dots,a_r)$ in $N$ give an $\mathcal L'$-structure on the same nonempty carrier, interpreting $c_i$ as $a_i$ (Mathlib, `FirstOrder.Language.withConstantsStructure`). An $\mathcal L$-sentence has the same truth value in an $\mathcal L'$-structure as in its reduct (Mathlib, `FirstOrder.Language.LHom.realize_onSentence`).
- Replacing the constants $c_i$ by variables: $\chi(c_1,\dots,c_r)$ holds in an $\mathcal L'$-structure exactly when $\chi$ holds in its reduct under the assignment $x_i\mapsto c_i$ (Mathlib, `FirstOrder.Language.BoundedFormula.realize_constantsVarsEquiv`), and the universal closure over the finitely many free variables $x_1,\dots,x_r$ holds exactly when the formula holds under every assignment of them (Mathlib, `FirstOrder.Language.Formula.realize_iAlls`).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
