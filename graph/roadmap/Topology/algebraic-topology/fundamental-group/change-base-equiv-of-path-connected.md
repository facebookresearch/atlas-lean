# Change Base Equiv Of Path Connected

If $X$ is path-connected, then for any two points $x, y \in X$ the fundamental groups of the action of $G$ on $X$ at $x$ and at
$y$ are isomorphic, compatibly with the products (as groups when $G$ is a group); an isomorphism is change of base point along the class of a chosen path from $x$ to $y$.

Here $G$ is a monoid (for example a group) acting on a topological space $X$ so that each map $z \mapsto g \cdot z$ is continuous; no topology on $G$ and no condition such as proper discontinuity is assumed. The fundamental group of the action at a base point $x$ consists of the pairs $(g, [\alpha])$ of $g \in G$ and a homotopy class, relative to the endpoints, of paths $\alpha$ from $x$ to $g \cdot x$, with product $(g, [\alpha]) (h, [\beta]) = (gh, [\alpha \cdot g\beta])$, where $\alpha \cdot g\beta$ runs through $\alpha$ first.

## Sources

- [`MathlibExt.ActionFundamentalGroup.changeBaseEquivOfPathConnected`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/FundamentalGroupoid/ActionFundamentalGroup.lean#L473).
