# Inverting a word product

Let $G$ be a group and let $(g_i)_{i\in I}$ be a family whose image generates $G$ as a subgroup. For a finite word $w$ of signed indices from $I$, write $P(w)$ for its ordered product, using $g_i$ for a positive letter and $g_i^{-1}$ for a negative one.

For any $w$, including the empty word, let $v$ be the word obtained by reading $w$ backwards and changing every sign. Then $P(v)=P(w)^{-1}$.

Source: Mathlib, [`Group.Generators.wordProd_invRev`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Group/WordProd.lean#L69 "Group.Generators.wordProd_invRev").
