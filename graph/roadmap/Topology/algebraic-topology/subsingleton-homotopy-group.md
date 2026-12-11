# Subsingleton homotopy Group

Let $E$ be a real vector space with a topology in which addition and scalar multiplication by reals are continuous, and let
$s \subseteq E$ be star-convex about a point $a$ of $s$. Then, for every type $N$, `HomotopyGroup N s a` of the subspace $s$
based at $a$ has at most one element. For a map $p \colon I^N \to s$ sending $\partial I^N$ to $a$, the map
$(t, u) \mapsto t a + (1 - t) p(u)$ takes values in $s$, equals $a$ whenever $u \in \partial I^N$, and joins $p$ (at $t = 0$) to
the constant map at $a$ (at $t = 1$), so every class equals the class of the constant map.

Here $N$ is a type indexing the coordinates of the cube $I^N = [0,1]^N$, and `HomotopyGroup N X x` is the set of continuous maps $p \colon I^N \to X$ sending the boundary $\partial I^N$ to the base point $x$, taken up to homotopy relative to $\partial I^N$; for $N = \{0, \dots, n-1\}$ it is $\pi_n(X, x)$.

## Sources

- [`StarConvex.subsingleton_homotopyGroup`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Homotopy/HomotopyGroupTrivial.lean#L197).
