# Of Fundamental Group Equiv

If $G$ has at most one element, the homomorphism $a \mapsto (1, [a^{-1}])$ is a group isomorphism from $\pi_1(X, x)$ onto the
fundamental group of the action of $G$ on $X$ at $x$. In the source group $\pi_1(X,x)$, the product $ab$ traverses $b$ first and then $a$.

Here $G$ is a group acting on a topological space $X$ so that each map $y \mapsto g \cdot y$ is continuous; no topology on $G$ and no condition such as proper discontinuity is assumed. The fundamental group of the action at a base point $x$ consists of the pairs $(g, [\alpha])$ of $g \in G$ and a homotopy class, relative to the endpoints, of paths $\alpha$ from $x$ to $g \cdot x$, with product $(g, [\alpha]) (h, [\beta]) = (gh, [\alpha \cdot g\beta])$, where $\alpha \cdot g\beta$ runs through $\alpha$ first.

## Sources

- [`MathlibExt.ActionFundamentalGroup.ofFundamentalGroupEquiv`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/FundamentalGroupoid/ActionFundamentalGroup.lean#L491).
