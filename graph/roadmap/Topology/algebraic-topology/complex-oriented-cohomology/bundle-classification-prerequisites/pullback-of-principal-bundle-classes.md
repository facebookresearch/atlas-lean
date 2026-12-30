# Pullback of principal bundles and of their classes

Let $G$ be a topological group, $p:P\to B$ a [principal $G$-bundle](principal-bundle-classes.md) and $f:A\to B$ a continuous map. Let $f^*P=A\times_BP=\{(a,x)\in A\times P:f(a)=p(x)\}$ with the subspace topology, the projection to $A$ and the action $(a,x)g=(a,xg)$.

1. $f^*P\to A$ is a principal $G$-bundle. If $h:p^{-1}(U)\to U\times G$ is an equivariant chart of $P$ over the open set $U$, then $(a,x)\mapsto(a,\operatorname{pr}_2h(x))$ is one of $f^*P$ over $f^{-1}(U)$.
2. Let $q:Q\to A$ be a principal $G$-bundle and $u:Q\to P$ a continuous $G$-equivariant map with $p\circ u=f\circ q$. Then $y\mapsto(q(y),u(y))$ is an isomorphism $Q\to f^*P$ over $A$.
3. Isomorphic bundles have isomorphic pullbacks, so $[P]\mapsto[f^*P]$ defines a map $f^*:\mathcal P_G(B)\to\mathcal P_G(A)$. Moreover $\mathrm{id}_B^*$ is the identity, and $(f\circ e)^*=e^*\circ f^*$ for every continuous map $e:A'\to A$.
4. Let $\mathcal T$ be the set of the topologies on the set $B\times G$ for which the projection $(b,g)\mapsto b$ and the action $(b,g)g'=(b,gg')$ form a principal $G$-bundle. Every principal $G$-bundle over $B$ is isomorphic to one of these. So $\mathcal P_G(B)$ is the quotient of $\mathcal T$ by the relation of isomorphism of the bundles, and in particular it is a set.

## Depends on

- [Principal bundles and associated bundles](principal-bundle-classes.md)

## Proof depends on

- [Morphisms of principal bundles are isomorphisms](principal-bundle-morphism.md), for items 2 and 3
- [Product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md) and [subspace topology](../../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md), for the continuity of the charts in item 1 and of the comparison maps in items 2 and 3

## Expansion

Compare the statement with the account of pullbacks in the cited notes.

## Sources

- Stephen A. Mitchell, [*Notes on principal bundles and classifying spaces*](https://sites.math.washington.edu/~mitchell/Notes/prin.pdf), University of Washington, June 2011, §2, pp. 2–3: background.

The statement in this form and its proof are derived here.
