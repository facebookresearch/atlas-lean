# Insert Cells old

Let $\mathcal C$ be a category with all colimits of size $w$, let $(g_i : A_i \to B_i)_{i \in I}$ be a family of maps indexed by a type $I$ of size $w$, and let $a_i : A_i \to X$ be attaching maps. For a finite subset $s \subseteq I$, $P_s$ is the pushout of $\coprod_{i \in s} A_i \to X$ (induced by the $a_i$) along $\coprod_{i \in s} g_i$, with root map $\rho_s : X \to P_s$ and cell maps $c_i : B_i \to P_s$ for $i \in s$. Assume $I$ has decidable equality, let $i \notin s$, and let $r : P_s \to Z$ and $b : B_i \to Z$. The family of maps $B_j \to Z$ indexed by $j \in s \cup \{i\}$ built from $r$ and $b$ (`insertCells`) takes, at every $j \in s$, the value $c_j \gg r$.

## Sources

- [`HomotopicalAlgebra.FinitePartialAttachment.insertCells_old`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/RelativeCellComplex/FinitePartialAttachmentInsertDesc.lean#L53).
