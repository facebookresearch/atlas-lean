# Semiconjugating two actions by taking a supremum

Let $G$ be a group and $L$ a complete lattice. Let $A$ and $B$ be actions of $G$ on $L$ by order isomorphisms; write $A_h,B_h$ for the isomorphisms associated to $h\in G$. Define $H(x)$ for $x\in L$ as the supremum over $h\in G$ of $A_h^{-1}(B_h(x))$, where the inverse is the inverse isomorphism. For each $g\in G$, one has $H(B_g(x))=A_g(H(x))$ for every $x\in L$.

## Sources

- Mathlib, [`Function.sSup_div_semiconj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SemiconjSup.lean#L109 "Function.sSup_div_semiconj").
