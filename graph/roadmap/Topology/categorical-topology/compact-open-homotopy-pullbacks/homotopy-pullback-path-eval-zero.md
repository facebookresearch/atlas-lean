# Homotopy Pullback Path eval Zero

Let $f \colon X \to B$ and $g \colon Y \to B$ be morphisms of `TopCat.{u}`. Their [homotopy pullback](homotopy-pullback.md) $X \times^h_B Y$ is the pullback in `TopCat` of $f \times g \colon X \times Y \to B \times B$ along the [endpoint map](path-endpoints.md) $PB \to B \times B$, where $PB$ is the compact-open [path object](path-object.md) of $B$. Thus a point is a triple $(x, y, \gamma)$ with $\gamma$ a path in $B$ from $f(x)$ at time $0$ to $g(y)$ at time $1$. The path of a point starts at the image of its left coordinate: as morphisms $X \times^h_B Y \to B$, the [path projection](homotopy-pullback-path.md) followed by [evaluation at $0$](path-eval-zero.md) equals the [left projection](homotopy-pullback-left.md) followed by $f$, that is, $\gamma(0) = f(x)$.

## Sources

- [`TopCat.homotopyPullbackPath_evalZero`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Category/TopCat/HomotopyPullback.lean#L114).
