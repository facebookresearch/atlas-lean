# Representing group elements by word sums

Let $G$ be an additive group, not necessarily commutative, and let $(a_i)_{i\in I}$ be a family whose image generates $G$ as an additive subgroup. For a finite word $w$ of signed indices from $I$, write $S(w)$ for its ordered sum, using $a_i$ for a positive letter and $-a_i$ for a negative one.

For each $x\in G$ there is a word $w$, possibly empty, with $S(w)=x$.

Source: Mathlib, [`AddGroup.Generators.wordSum_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Group/WordProd.lean#L48 "AddGroup.Generators.wordSum_surjective").
