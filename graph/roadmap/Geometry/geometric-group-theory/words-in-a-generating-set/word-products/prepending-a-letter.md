# Prepending a letter to a word product

Let $G$ be a group and let $(g_i)_{i\in I}$ be a family whose image generates $G$ as a subgroup. For a finite word $w$ of signed indices from $I$, write $P(w)$ for its ordered product, using $g_i$ for a positive letter and $g_i^{-1}$ for a negative one.

Fix $i\in I$ and any word $w$, including the empty word. Adding a positive letter $i$ at the front gives a word with product $g_i P(w)$; adding a negative letter $i$ there gives a word with product $g_i^{-1}P(w)$.

Source: Mathlib, [`Group.Generators.wordProd_cons`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Group/WordProd.lean#L61 "Group.Generators.wordProd_cons").
