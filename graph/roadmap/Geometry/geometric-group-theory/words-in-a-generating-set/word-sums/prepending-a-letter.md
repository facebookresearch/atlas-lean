# Prepending a letter to a word sum

Let $G$ be an additive group, not necessarily commutative, and let $(a_i)_{i\in I}$ be a family whose image generates $G$ as an additive subgroup. For a finite word $w$ of signed indices from $I$, write $S(w)$ for its ordered sum, using $a_i$ for a positive letter and $-a_i$ for a negative one.

Fix $i\in I$ and any word $w$, including the empty word. Adding a positive letter $i$ at the front gives a word with sum $a_i+S(w)$; adding a negative letter $i$ there gives a word with sum $(-a_i)+S(w)$.

Source: Mathlib, [`AddGroup.Generators.wordSum_cons`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Group/WordProd.lean#L60 "AddGroup.Generators.wordSum_cons").
