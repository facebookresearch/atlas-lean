# Order comparison on a chosen small copy

Let $A$ be a preordered type with a chosen equivalent copy in a specified universe, and let $e$ be the equivalence from $A$ to that copy. Give the copy the transported preorder: compare two of its points by comparing their inverse images under $e$ in $A$. Then $e(x)\le e(y)$ exactly when $x\le y$, for every $x,y$ in $A$.

## Sources

- Mathlib, [`equivShrink_le_equivShrink`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Shrink.lean#L65 "equivShrink_le_equivShrink").
