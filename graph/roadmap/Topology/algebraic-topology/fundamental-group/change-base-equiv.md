# Independence of the base point

Let $\gamma$ be a homotopy class, relative to the endpoints, of paths from $x$ to $y$ in $X$. Then
$(g, [\alpha]) \mapsto (g, [\gamma^{-1} \cdot \alpha \cdot g\gamma])$ is an isomorphism, compatible with the products, from the fundamental group of the
action of $G$ on $X$ at $x$ onto the one at $y$ (a group isomorphism when $G$ is a group), whose inverse is change of base point along $\gamma^{-1}$. It preserves the holonomy:
both elements have the same component $g$.

Here $G$ is a monoid (for example a group) acting on a topological space $X$ so that each map $z \mapsto g \cdot z$ is continuous; no topology on $G$ and no condition such as proper discontinuity is assumed. The fundamental group of the action at a base point $x$ consists of the pairs $(g, [\alpha])$ of $g \in G$ and a homotopy class, relative to the endpoints, of paths $\alpha$ from $x$ to $g \cdot x$, with product $(g, [\alpha]) (h, [\beta]) = (gh, [\alpha \cdot g\beta])$, where $\alpha \cdot g\beta$ runs through $\alpha$ first.

## Sources

- [`MathlibExt.ActionFundamentalGroup.changeBaseEquiv`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/FundamentalGroupoid/ActionFundamentalGroup.lean#L455).
