# Span under an elementary change of generators

Let $R$ be a ring with identity, not necessarily commutative, and let $M$ be a left $R$-module. Let $(v_t)_{t\in I}$ be a family in $M$ indexed by a set $I$ with decidable equality. For distinct $i,j\in I$ and any $r\in R$, set $w_j=v_j+rv_i$ and $w_t=v_t$ for $t\ne j$. The two families have the same [span](../../LinearAlgebra/bases-and-dimension/span.md):

$$
\operatorname{span}_R\{w_t:t\in I\}=\operatorname{span}_R\{v_t:t\in I\}.
$$

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/LinearAlgebra/Span/Defs.lean`, `Submodule.span_range_update_add_smul` (line 640).
