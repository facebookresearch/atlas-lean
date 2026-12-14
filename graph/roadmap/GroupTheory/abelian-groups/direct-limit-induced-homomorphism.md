# Homomorphism of direct limits induced by a map of directed systems of abelian groups

Let $\iota$ be a preordered set, and let $(G_i, f_{ij})$ and $(G'_i, f'_{ij})$ be two systems of abelian groups indexed by $\iota$: abelian groups $G_i$ and $G'_i$ for $i \in \iota$, and homomorphisms $f_{ij}\colon G_i \to G_j$ and $f'_{ij}\colon G'_i \to G'_j$ for $i \le j$, satisfying the identity and composition laws for transition maps. Let $g_i\colon G_i \to G'_i$ be homomorphisms with $g_j \circ f_{ij} = f'_{ij} \circ g_i$ for all $i \le j$. The induced map is the homomorphism $\varinjlim G_i \to \varinjlim G'_i$ of direct limits whose composition with the canonical map from $G_i$ equals $g_i$ followed by the canonical map from $G'_i$. The canonical maps into the limits need not be injective.

## Sources

- Pinned Mathlib: [`AddCommGroup.DirectLimit.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Colimit/Module.lean), the induced additive homomorphism. The same module proves the formula on canonical images as `AddCommGroup.DirectLimit.map_apply_of`.
