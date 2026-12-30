# The value of a term depends only on its variables

Let $L$ be a first-order language, $M$ an $L$-structure and $t$ a [term](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) of $L$ over a set $\alpha$ of variables. Let $S\subseteq\alpha$ contain every variable that occurs in $t$, and write $t|_S$ for $t$ read as a term over $S$. For every assignment $v:\alpha\to M$, with restriction $v|_S:S\to M$, the [value](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/evaluation-of-first-order-terms.md) of $t|_S$ under $v|_S$ is the value of $t$ under $v$:

$$
(t|_S)^M[v|_S]=t^M[v].
$$

Hence two assignments that agree on $S$ give $t$ the same value.

The declaration takes a decidable equality on $\alpha$, which it uses to form the finite set of variables that occur in $t$.

## Sources

Mathlib, [`FirstOrder.Language.Term.realize_restrictVar'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Semantics.lean#L148-L150 "FirstOrder.Language.Term.realize_restrictVar'"), with the [variables that occur in a term](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Syntax.lean#L102-L106 "FirstOrder.Language.Term.varFinset"), the [restriction of a term to a set of variables](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Syntax.lean#L147-L152 "FirstOrder.Language.Term.restrictVar") and the [value of a term](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Semantics.lean#L68-L71 "FirstOrder.Language.Term.realize").
