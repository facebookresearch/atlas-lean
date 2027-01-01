# Local charts of associated bundles

Let $G$ be a topological group, $p:P\to B$ a [principal $G$-bundle](principal-bundle-classes.md), and $F$ a space with a continuous left action $G\times F\to F$. Write $[x,v]$ for the class of $(x,v)$ in $P\times_GF$ and $\pi[x,v]=p(x)$.

1. The quotient map $P\times F\to P\times_GF$ is open, and $\pi:P\times_GF\to B$ is well defined and continuous. If $h:p^{-1}(U)\to U\times G$ is an equivariant chart over the open set $U$ and $\gamma=\operatorname{pr}_2\circ h$, then

    $$
    \pi^{-1}(U)\to U\times F,\qquad[x,v]\mapsto(p(x),\gamma(x)v)
    $$

    is a homeomorphism over $U$ with the inverse $(b,v)\mapsto[h^{-1}(b,e),v]$. So $\pi$ is locally a product with the fibre $F$ over the members of the cover, for every $F$. If $F\ne\varnothing$, then $\pi$ is surjective, since every point of $B$ lies in some $U$ and $(b,v)\mapsto[h^{-1}(b,e),v]$ hits the fibre over $b$; so $\pi$ is a fibre bundle with the fibre $F$, also under a convention that asks for a surjective projection. If $F=\varnothing$, the total space is empty, and $\pi$ is not surjective when $B\ne\varnothing$.
2. For two charts $h,h'$ over $U$ and $U'$ there is a continuous map $t:U\cap U'\to G$ with $h'(h^{-1}(b,g))=(b,t(b)g)$, and the corresponding charts of $P\times_GF$ differ by $(b,v)\mapsto(b,t(b)v)$. In particular, if $F=\mathbb C^r$ and $G$ acts by linear maps, then $P\times_G\mathbb C^r$ is a [complex vector bundle](complex-vector-bundles.md) of rank $r$ over $B$.
3. An isomorphism $u:P\to Q$ of principal $G$-bundles over $B$ induces the homeomorphism $[x,v]\mapsto[u(x),v]$ over $B$. For a continuous map $f:A\to B$ the map

    $$
    f^*P\times_GF\to A\times_B(P\times_GF),\qquad[(a,x),v]\mapsto(a,[x,v])
    $$

    is a homeomorphism over $A$.
4. Let $F$ be a right $G$-space instead, and let $gv=vg^{-1}$ be the corresponding left action. Then the orbit space of the diagonal right action on $P\times F$ is $P\times_GF$ for this left action.

## Depends on

- [Principal bundles and associated bundles](principal-bundle-classes.md)
- [Pullback of principal bundles and of their classes](pullback-of-principal-bundle-classes.md), for $f^*P$

## Proof depends on

- [Quotient topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Complex vector bundles of fixed rank](complex-vector-bundles.md), for the definition of a complex vector bundle in item 2
- [Pullback of principal bundles and of their classes](pullback-of-principal-bundle-classes.md), item 1

## Expansion

Compare the statement with the account of associated bundles in the cited notes.

## Sources

- Stephen A. Mitchell, [*Notes on principal bundles and classifying spaces*](https://sites.math.washington.edu/~mitchell/Notes/prin.pdf), University of Washington, June 2011, §3, pp. 4 and 6: background.

The statement in this form and its proof are derived here.
