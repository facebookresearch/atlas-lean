# Classification of tree automorphisms: elliptic versus hyperbolic

Every automorphism $g$ of a Serre tree $T$ is either elliptic (fixes a vertex, translation length $0$), an edge inversion (swaps an oriented edge with its reverse), or hyperbolic (translates along a unique bi-infinite geodesic axis $A_g \subseteq T$ by positive integer length $\ell(g) = \min_{v \in V(T)} d(v, gv) \ge 1$).

Let $T$ be a Serre tree with combinatorial vertex metric $d$, and for any automorphism $g \in \operatorname{Aut}(T)$ define its **translation length** by

$$
\ell(g) = \min_{v \in V(T)} d(v, g v) \in \mathbb{N},
\qquad
\operatorname{Min}(g) = \{v \in V(T) : d(v, g v) = \ell(g)\}.
$$

**Theorem (Tits, 1970; Serre, Ch. I, §6.4, Proposition 24).** For every automorphism $g \in \operatorname{Aut}(T)$:

1. If $g$ preserves an edge with inversion ($g(e) = \bar{e}$ for some $e \in E(T)$), then $\ell(g) = 1$ and $g$ fixes no vertex (in an inversion-free action, this case cannot occur).
2. If $g$ is without inversions and $\ell(g) = 0$, then $g$ is **elliptic**: $\operatorname{Min}(g) = \operatorname{Fix}(g)$ is a nonempty subtree of $T$.
3. If $g$ is without inversions and $\ell(g) \ge 1$, then $g$ is **hyperbolic**: the minimal set $A_g = \operatorname{Min}(g)$ is a unique $g$-invariant bi-infinite geodesic line (the **axis** of $g$) on which $g$ acts by translation of distance $\ell(g) \ge 1$. Moreover, for every vertex $v \in V(T)$,

    $$
    d(v, g v) = \ell(g) + 2\, d(v, A_g).
    $$

**Proof outline.** Choose $v \in \operatorname{Min}(g)$ realizing $\ell = \ell(g) = d(v, gv)$, and let $P = [v, gv]$ be the unique reduced path from $v$ to $gv$. Consider the intersection $P \cap g(P)$, which is a subpath of $P$ starting at $gv$ of some length $k \in \{0, 1, \dots, \ell\}$. If $k = \ell$, then $g(P) = P$ reversed, so $g$ fixes the midpoint vertex of $P$ (if $\ell$ is even, contradicting $\ell > 0$) or inverts the middle edge of $P$ (if $\ell$ is odd). If $1 \le k < \ell$, let $x$ be the vertex on $P$ at distance $k$ from $gv$ (so $x$ is at distance $\ell - k$ from $v$); then $g(v)$ lies at distance $k$ from $x$ along $g(P)$ as well, forcing the vertex $y$ at distance $1$ from $gv$ toward $v$ to satisfy $d(y, g(y)) = \ell - 2 < \ell$, contradicting minimality of $\ell$. Hence $k = 0$: the path $P$ and its translate $g(P)$ meet only at $gv$, so the union $\bigcup_{n \in \mathbb{Z}} g^n(P)$ is a reduced bi-infinite line $A_g$ on which $g$ translates by $\ell(g)$.

## Depends on

- [Serre graphs and inversion-free group actions on trees](serre-graph-and-inversion-free-action.md)
- [Displacement function and axes of an isometry](../../metric-geometry/nonpositive-curvature/cat-0-spaces/displacement-and-axes-of-an-isometry.md)

## Proof depends on

- [Serre graphs and inversion-free group actions on trees](serre-graph-and-inversion-free-action.md)

## Sources

- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter I, Section 6.4, Proposition 24.
- Jacques Tits, *Sur le groupe des automorphismes d'un arbre*, in *Essays on Topology and Related Topics (Mémoires dédiés à Georges de Rham)*, Springer, 1970, 188–211, [DOI 10.1007/978-3-642-49197-9_18](https://doi.org/10.1007/978-3-642-49197-9_18).
