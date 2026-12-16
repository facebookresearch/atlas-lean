# Evaluating a word by addition

Let $G$ be an additive group, not necessarily commutative, and let $(a_i)_{i\in I}$ be a family whose image generates $G$ as an additive subgroup. A word is a finite list of indices from $I$, each with a sign. Its value is the sum in list order, taking $a_i$ for a positive letter and $-a_i$ for a negative one. The empty sum is $0$. In the signed list, true denotes the positive sign and false the negative sign.

Equivalently, take the class of the word in the free additive group on $I$ and apply the homomorphism sending the free generator at $i$ to $a_i$.

Source: Mathlib, [`AddGroup.Generators.wordSum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Group/WordProd.lean#L43 "AddGroup.Generators.wordSum").
