# Mayer–Vietoris diagram for Poincaré duality with compact supports over a union of two open sets

Let $R$ be a [commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md), $M$ a [topological $n$-manifold](../../manifolds-geometric-topology/topological-manifold.md) with $n \ge 0$, and fix an [$R$-orientation](homological-orientation.md) of $M$. Let $U, V \subseteq M$ be [open](../../topological-spaces/topological-space.md) subsets with $M = U \cup V$, and give $U$, $V$ and $U \cap V$ the $R$-orientations induced by restriction of the orientation of $M$.

For each open $W \subseteq M$ with its induced $R$-orientation, each compact $K \subseteq W$ [determines a unique class](manifold-homology-relative-compact-set.md) $\mu_K \in H_n(W, W \setminus K; R)$ restricting to the orientation at each point of $K$, and for each integer $k$ the [relative cap products](relative-cap-product.md) $x \mapsto \mu_K \frown x$ from [relative cohomology](../homology-cohomology/relative-cohomology.md) $H^k(W, W \setminus K; R)$ to [singular homology](../homology-cohomology/singular-homology-functor.md) $H_{n-k}(W; R)$ induce in the [direct limit](../homology-cohomology/part-01/direct-limit-abelian-groups.md) over $K$ a homomorphism $D_W \colon H^k_c(W; R) \to H_{n-k}(W; R)$, where $H^k_c$ is [cohomology with compact supports](../homology-cohomology/part-01/cohomology-compact-supports.md).

Then there is a diagram of [Mayer–Vietoris sequences](../homology-cohomology/mayer-vietoris.md), commutative up to sign:

$$
\cdots \to H^k_c(U \cap V; R) \to H^k_c(U; R) \oplus H^k_c(V; R) \to H^k_c(M; R) \to H^{k+1}_c(U \cap V; R) \to \cdots
$$

$$
\cdots \to H_{n-k}(U \cap V; R) \to H_{n-k}(U; R) \oplus H_{n-k}(V; R) \to H_{n-k}(M; R) \to H_{n-k-1}(U \cap V; R) \to \cdots
$$

Both rows are [exact](../../../Algebra/modules/exact-sequence-groups.md). The vertical maps, from left to right, are $D_{U \cap V}$, $D_U \oplus -D_V$, $D_M$ and $D_{U \cap V}$, the last from $H^{k+1}_c(U \cap V; R)$ to $H_{n-k-1}(U \cap V; R)$. The diagram commutes up to a sign depending only on $k$.

For $k < 0$ the compact-support cohomology groups are zero, and for $n - k < 0$ the homology groups are zero. If $U \cap V = \varnothing$, the intersection terms on both rows are zero. If $R = 0$, all groups are zero.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [R-orientation of a topological manifold](homological-orientation.md)
- [Singular homology functor](../homology-cohomology/singular-homology-functor.md)
- [Relative cap pairings](relative-cap-product.md)
- [Topological manifold](../../manifolds-geometric-topology/topological-manifold.md)
- [For a compact subset $A$ of a topological $n$-manifold $M$ and a commutative ring $R$: $H_i(M, M - A; R) = 0$ for $i > n$, and a section of $M_R \to M$ determines a unique class in $H_n(M, M - A; R)$ restricting to it at each point of $A$](manifold-homology-relative-compact-set.md)
- [Relative singular cohomology](../homology-cohomology/relative-cohomology.md)
- [Singular cohomology with compact supports H^k_c(X; G): the direct limit of the groups H^k(X, X − K; G) over compact subsets K](../homology-cohomology/part-01/cohomology-compact-supports.md)
- [Directed sets, directed systems and direct limits of abelian groups](../homology-cohomology/part-01/direct-limit-abelian-groups.md)
- [The singular homology Mayer–Vietoris sequence](../homology-cohomology/mayer-vietoris.md)
- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Exact pair of maps and exact sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)
- [Topological space](../../topological-spaces/topological-space.md)

## Proof depends on

- [Excision in relative singular homology](../homology-cohomology/excision.md)
- [Boundary formula for the cap product of singular chains and cochains: $\partial(\sigma \frown \varphi) = (-1)^l(\partial\sigma \frown \varphi - \sigma \frown \delta\varphi)$ for a cochain $\varphi$ of degree $l$](../homology-cohomology/part-01/cap-product-boundary-formula.md)
- [Small singular chains](../homology-cohomology/small-singular-chains.md)

## Expansion

- Prove that every compact subset of $U \cap V$ lies in $K \cap L$ for some compact $K \subseteq U$ and $L \subseteq V$ (used without proof in Hatcher, Section 3.3, proof of Lemma 3.36, p. 246).
- Prove that every compact subset of $U \cup V$ lies in $K \cup L$ for some compact $K \subseteq U$ and $L \subseteq V$ (used without proof in Hatcher, Section 3.3, proof of Lemma 3.36, p. 246).
- Prove that a direct limit of exact sequences of abelian groups is exact (left as an exercise in Hatcher, Section 3.3, proof of Lemma 3.36, p. 246).

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002, Section 3.3, pp. 245–247 (duality maps p. 245, Lemma 3.36 p. 246 with proof pp. 246–247).
