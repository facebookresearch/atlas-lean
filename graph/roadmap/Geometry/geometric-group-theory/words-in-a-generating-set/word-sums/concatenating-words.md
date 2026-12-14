# Sum of two concatenated words

Let $G$ be an additive group, not necessarily commutative, and let $(a_i)_{i\in I}$ be a family whose image generates $G$ as an additive subgroup. For a finite word $w$ of signed indices from $I$, write $S(w)$ for its ordered sum, using $a_i$ for a positive letter and $-a_i$ for a negative one.

For any two such words $u$ and $v$, either of which may be empty, let $uv$ denote $u$ followed by $v$. Then $S(uv)=S(u)+S(v)$.

Source: Mathlib, [`AddGroup.Generators.wordSum_append`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Group/WordProd.lean#L64 "AddGroup.Generators.wordSum_append").
