# Lift projection

Let $\mathcal C$ be a category enriched in simplicial sets and $K : J \to \mathrm{EnrichedDiagram}(\mathcal C)$ a diagram of enriched functors from $\mathcal C$ to marked simplicial sets such that, for every object $x$, the diagram $j \mapsto K_j(x)$ of marked simplicial sets has a limit. Let $L$ be the enriched diagram $x \mapsto \lim_j K_j(x)$, with projections $\pi_j : L \to K_j$. For every cone $q$ over $K$ with induced map $\ell : q_{\mathrm{pt}} \to L$ and every $j \in J$, $\ell \gg \pi_j = q_j$.

## Sources

- [`SSet.Marked.EnrichedLimit.lift_projection`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/SimplicialSet/Marked/EnrichedLimits.lean#L103).
