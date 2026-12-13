# Path Eval One

Let $B$ be a topological space, an object of `TopCat.{u}`, and write $PB$ for its compact-open [path object](path-object.md). The continuous map $\mathrm{ev}_1 \colon PB \to B$, $\gamma \mapsto \gamma(1)$, evaluates a path at time $1$; it is continuous because evaluation at a fixed point is continuous for the compact-open topology.

## Sources

- [`TopCat.pathEvalOne`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Category/TopCat/HomotopyPullback.lean#L46).
