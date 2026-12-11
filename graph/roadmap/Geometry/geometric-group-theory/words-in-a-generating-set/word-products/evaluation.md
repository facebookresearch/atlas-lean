# Evaluating a word by multiplication

Let $G$ be a group and let $(g_i)_{i\in I}$ be a family whose image generates $G$ as a subgroup. A word is a finite list of indices from $I$, each with a sign. Its value is the product in list order, taking $g_i$ for a positive letter and $g_i^{-1}$ for a negative one. The empty product is $1$. In the signed list, true denotes the positive sign and false the negative sign.

Equivalently, take the class of the word in the free group on $I$ and apply the homomorphism sending the free generator at $i$ to $g_i$.

Source: Mathlib, [`Group.Generators.wordProd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Group/WordProd.lean#L45 "Group.Generators.wordProd").
