# The canonical algebra isomorphism between localizations at the same submonoid

Let $R$ be a commutative semiring, $M$ a multiplicative submonoid of $R$, and $S,Q$ commutative $R$-algebras both localizing $R$ at $M$. There is a canonical $R$-algebra isomorphism from $S$ to $Q$ taking the fraction represented by $(a,m)$ in $S$ to the fraction represented by the same $a\in R$ and $m\in M$ in $Q$. Fractions here multiply the image of $a$ by the inverse of the unit given by $m$; if $0\in M$, both localizations are zero semirings.

## Sources

- Mathlib, [`IsLocalization.algEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Basic.lean#L169 "IsLocalization.algEquiv").
