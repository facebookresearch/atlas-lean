# Homotopy Group Mul Equiv

Let $X$ and $Y$ be topological spaces, let $e \colon X \to Y$ be a homeomorphism, let $x \in X$ and let $N$ be a nonempty type
with decidable equality. Then the class of $p$ going to the class of $e \circ p$ is a group isomorphism from `HomotopyGroup N X x`
onto `HomotopyGroup N Y (e x)`, based at $e(x)$.

Here $N$ is a type indexing the coordinates of the cube $I^N = [0,1]^N$, and `HomotopyGroup N X x` is the set of continuous maps $p \colon I^N \to X$ sending the boundary $\partial I^N$ to the base point $x$, taken up to homotopy relative to $\partial I^N$; for $N = \{0, \dots, n-1\}$ it is $\pi_n(X, x)$. The group structure is concatenation along one coordinate of the cube, which needs $N$ nonempty; for
$N = \{0, \dots, n-1\}$ with $n \ge 1$ the isomorphism is $\pi_n(X, x) \cong \pi_n(Y, e(x))$.

## Sources

- [`Homeomorph.homotopyGroupMulEquiv`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Homotopy/HomotopyGroupTrivial.lean#L160).
