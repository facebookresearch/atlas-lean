# Homotopy Group Equiv

Let $X$ and $Y$ be topological spaces, let $e \colon X \to Y$ be a homeomorphism and let $x \in X$. Then $e$ induces a bijection
from `HomotopyGroup N X x` onto `HomotopyGroup N Y (e x)`, based at $e(x)$, sending the class of $p$ to the class of
$e \circ p$; its inverse is induced in the same way by $e^{-1}$.

Here $N$ is a type indexing the coordinates of the cube $I^N = [0,1]^N$, and `HomotopyGroup N X x` is the set of continuous maps $p \colon I^N \to X$ sending the boundary $\partial I^N$ to the base point $x$, taken up to homotopy relative to $\partial I^N$; for $N = \{0, \dots, n-1\}$ it is $\pi_n(X, x)$. No group structure is used, and for empty $N$, where these sets are the sets of path
components of $X$ and of $Y$, it holds as well.

## Sources

- [`Homeomorph.homotopyGroupEquiv`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Homotopy/HomotopyGroupTrivial.lean#L142).
