# Poincaré duality for noncompact manifolds: H^k_c(M; R) ≅ H_{n−k}(M; R) for an R-oriented n-manifold M

Let $R$ be a commutative ring with identity and $M$ an $n$-manifold, not necessarily compact, with an $R$-orientation. For each compact $K \subseteq M$, let $\mu_K \in H_n(M, M - K; R)$ be the unique class whose image in $H_n(M, M - x; R)$ is the orientation at $x$ for every $x \in K$. The relative cap products $\alpha \mapsto \mu_K \frown \alpha$, $H^k(M, M - K; R) \to H_{n-k}(M; R)$, are compatible with the maps of the directed system. They therefore define a map $D_M\colon H^k_c(M; R) \to H_{n-k}(M; R)$ on cohomology with compact supports. For every $k$, $D_M$ is an isomorphism of $R$-modules.

## Proof sketch

If $D_U$, $D_V$ and $D_{U \cap V}$ are isomorphisms for open $U, V \subseteq M$, so is $D_{U \cup V}$. The Mayer–Vietoris sequences for cohomology with compact supports and for singular homology form a diagram commuting up to sign, and the five lemma applies. For increasing unions of open sets, use exactness of direct limits and that homology commutes with directed unions of open sets. For $M = \mathbb{R}^n$, compute directly using balls. Finite unions of convex sets, then countable unions, give all open subsets of $\mathbb{R}^n$, hence chart domains. Zorn's lemma yields a maximal open set on which duality holds, and it must be $M$.

## Expansion

A good expansion of this node links each result it uses: Singular cohomology with compact supports H^k_c(X; G): the direct limit of the groups H^k(X, X − K; G) over compact subsets K; Direct limits over a directed set are exact: a directed system of exact sequences of modules over a ring has an exact direct limit sequence; Mayer–Vietoris exact sequence for singular cohomology with compact supports of open subsets $U, V$ of a manifold: $\cdots \to H^k_c(U \cap V) \to H^k_c(U) \oplus H^k_c(V) \to H^k_c(U \cup V) \to H^{k+1}_c(U \cap V) \to \cdots$; For a topological space that is the union of a directed family of open subsets, the inclusions induce an isomorphism from the direct limit of their singular homology groups onto the singular homology of the space.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [R-orientation of a topological manifold](homological-orientation.md)
- [Singular homology functor](../homology-cohomology/singular-homology-functor.md)
- [Relative cap pairings](relative-cap-product.md)
- [Topological manifold](../../manifolds-geometric-topology/topological-manifold.md)
- [For a compact subset $A$ of a topological $n$-manifold $M$ and a commutative ring $R$: $H_i(M, M - A; R) = 0$ for $i > n$, and a section of $M_R \to M$ determines a unique class in $H_n(M, M - A; R)$ restricting to it at each point of $A$](manifold-homology-relative-compact-set.md)

## Proof depends on

- [Original Grp Cat five Lemma](../../../Algebra/categories-of-algebraic-structures/groups-and-monoids/exact-sequences-of-groups/exactness-transport/original-grp-cat-five-lemma.md)
- [The singular homology Mayer–Vietoris sequence](../homology-cohomology/mayer-vietoris.md)
- [Zorn's lemma](../../../Order/ordered-sets/zorns-lemma.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
