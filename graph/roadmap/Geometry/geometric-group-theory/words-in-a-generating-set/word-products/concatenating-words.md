# Product of two concatenated words

Let $G$ be a group and let $(g_i)_{i\in I}$ be a family whose image generates $G$ as a subgroup. For a finite word $w$ of signed indices from $I$, write $P(w)$ for its ordered product, using $g_i$ for a positive letter and $g_i^{-1}$ for a negative one.

For any two such words $u$ and $v$, either of which may be empty, let $uv$ denote $u$ followed by $v$. Then $P(uv)=P(u)P(v)$.

Source: Mathlib, [`Group.Generators.wordProd_append`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Group/WordProd.lean#L65 "Group.Generators.wordProd_append").
