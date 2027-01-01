# Holonomy injective

If any two paths in $X$ with the same endpoints are homotopic relative to the endpoints, the holonomy $(g, [\alpha]) \mapsto g$ of the
fundamental group of the action of $G$ on $X$ at $x$ is injective. The special case of a simply connected $X$ is the usual
statement; $X$ need not be path-connected.

Here $G$ is a group acting on a topological space $X$ so that each map $y \mapsto g \cdot y$ is continuous; no topology on $G$ and no condition such as proper discontinuity is assumed. The fundamental group of the action at a base point $x$ consists of the pairs $(g, [\alpha])$ of $g \in G$ and a homotopy class, relative to the endpoints, of paths $\alpha$ from $x$ to $g \cdot x$, with product $(g, [\alpha]) (h, [\beta]) = (gh, [\alpha \cdot g\beta])$, where $\alpha \cdot g\beta$ runs through $\alpha$ first.

## Sources

- [`MathlibExt.ActionFundamentalGroup.holonomy_injective`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/AlgebraicTopology/FundamentalGroupoid/ActionFundamentalGroup.lean#L317).
