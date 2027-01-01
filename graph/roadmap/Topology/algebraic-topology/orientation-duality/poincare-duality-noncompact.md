# Poincaré duality for noncompact manifolds: H^k_c(M; R) ≅ H_{n−k}(M; R) for an R-oriented n-manifold M

Let $R$ be a commutative ring with identity and $M$ an $n$-manifold, not necessarily compact, with an $R$-orientation. For each compact $K \subseteq M$, let $\mu_K \in H_n(M, M - K; R)$ be the unique class whose image in $H_n(M, M - x; R)$ is the orientation at $x$ for every $x \in K$. The relative cap products $\alpha \mapsto \mu_K \frown \alpha$, $H^k(M, M - K; R) \to H_{n-k}(M; R)$, are compatible with the maps of the directed system. They therefore define a map $D_M\colon H^k_c(M; R) \to H_{n-k}(M; R)$ on cohomology with compact supports. For every $k$, $D_M$ is an isomorphism of $R$-modules.

## Proof sketch

If $D_U$, $D_V$ and $D_{U \cap V}$ are isomorphisms for open $U, V \subseteq M$, so is $D_{U \cup V}$. The Mayer–Vietoris sequences for cohomology with compact supports and for singular homology form a diagram commuting up to sign, and the five lemma applies. For increasing unions of open sets, use exactness of direct limits and that homology commutes with directed unions of open sets. For $M = \mathbb{R}^n$, compute directly using balls. Finite unions of convex sets, then countable unions, give all open subsets of $\mathbb{R}^n$, hence chart domains. Zorn's lemma yields a maximal open set on which duality holds, and it must be $M$.

## Expansion

- Prove that for compact $K \subseteq L \subseteq M$ with inclusion $i$ of pairs, $i_*(\mu_L) \frown x = \mu_L \frown i^*(x)$ for all $x \in H^k(M, M \setminus K; R)$ (used without proof in Hatcher, Section 3.3, p. 245).
- Prove that the identity map of the $n$-simplex $\Delta^n$ is a relative cycle whose class $[\Delta^n]$ generates $H_n(\Delta^n, \partial\Delta^n; R)$ (used without proof in Hatcher, Section 3.3, proof of Theorem 3.35, p. 248).
- Prove that regarding $\mathbb{R}^n$ as the interior of $\Delta^n$ identifies $D_{\mathbb{R}^n}$ with the map $H^k(\Delta^n, \partial\Delta^n; R) \to H_{n-k}(\Delta^n; R)$ given by cap product with a unit times $[\Delta^n]$ (used without proof in Hatcher, Section 3.3, proof of Theorem 3.35, p. 248).
- Prove that $H^n(\Delta^n, \partial\Delta^n; R) \cong \operatorname{Hom}(H_n(\Delta^n, \partial\Delta^n; R), R)$ (used without proof in Hatcher, Section 3.3, proof of Theorem 3.35, p. 248).
- Prove that the last vertex of $\Delta^n$ represents a generator of $H_0(\Delta^n; R)$ (used without proof in Hatcher, Section 3.3, proof of Theorem 3.35, p. 248).
- Prove that every open subset of $\mathbb{R}^n$ is a countable union of nonempty bounded convex open sets (used without proof in Hatcher, Section 3.3, proof of Theorem 3.35, p. 248).
- Prove that a closed manifold is a finite union of open subsets homeomorphic to $\mathbb{R}^n$ (used without proof in Hatcher, Section 3.3, proof of Theorem 3.35, p. 248).
- Prove that every [compact subset](../../compactness/compact-subsets/compact-subset.md) of a union of an increasing sequence, more generally a totally ordered family, of open sets is contained in some member of the family (used without proof in Hatcher, Section 3.3, proof of Theorem 3.35, p. 248).

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [R-orientation of a topological manifold](homological-orientation.md)
- [Singular homology functor](../homology-cohomology/singular-homology-functor.md)
- [Relative cap pairings](relative-cap-product.md)
- [Topological manifold](../../manifolds-geometric-topology/topological-manifold.md)
- [For a compact subset $A$ of a topological $n$-manifold $M$ and a commutative ring $R$: $H_i(M, M - A; R) = 0$ for $i > n$, and a section of $M_R \to M$ determines a unique class in $H_n(M, M - A; R)$ restricting to it at each point of $A$](manifold-homology-relative-compact-set.md)
- [Singular cohomology with compact supports H^k_c(X; G): the direct limit of the groups H^k(X, X − K; G) over compact subsets K](../homology-cohomology/part-01/cohomology-compact-supports.md)
- [Relative singular cohomology](../homology-cohomology/relative-cohomology.md)
- [Directed sets, directed systems and direct limits of abelian groups](../homology-cohomology/part-01/direct-limit-abelian-groups.md)

## Proof depends on

- [Original Grp Cat five Lemma](../../../Algebra/not-yet-classified/exactness-transport/original-grp-cat-five-lemma.md)
- [The singular homology Mayer–Vietoris sequence](../homology-cohomology/mayer-vietoris.md)
- [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)
- [Mayer–Vietoris diagram for Poincaré duality with compact supports over a union of two open sets](mayer-vietoris-duality-diagram.md)
- [The direct limit of singular homology over a directed family of subspaces containing all compact sets](../homology-cohomology/part-01/singular-homology-directed-union.md)
- [Excision in relative singular homology](../homology-cohomology/excision.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
