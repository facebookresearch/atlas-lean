# Lifting (g, K)-maps from a Harish-Chandra module into SF-representations

Let $G$ be a connected linear reductive real [Lie group](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md) with a maximal [compact](../../../Topology/compactness/compact-subsets/compact-subset.md) subgroup $K$, carrying its maximal scale structure. Let $V$ be a [Harish-Chandra module](harish-chandra-modules.md) and $V^\infty$ its SF-globalization, which is unique up to isomorphism by the [Casselman–Wallach globalization theorem](casselman-wallach-globalization.md). For every SF-representation $(\pi, E)$ of $G$, restriction to $V$,
$$\mathrm{Hom}_G(V^\infty, E) \to \mathrm{Hom}_{(\mathfrak{g}, K)}(V, E^{K\text{-fin}}), \qquad T^\infty \mapsto T^\infty|_V,$$
from the continuous $G$-equivariant linear maps $V^\infty \to E$ to the [$(\mathfrak{g}, K)$-module](g-k-modules-and-harish-chandra-homomorphism.md) maps from $V$ into the [$K$-finite vectors](../../lie-and-topological-representations/smooth-and-k-finite-vectors.md) of $E$, is a linear isomorphism.

## Depends on

- [Lie group](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Harish-Chandra modules](harish-chandra-modules.md)
- [Casselman–Wallach globalization theorem](casselman-wallach-globalization.md)
- [(g, K)-modules, the centre of the enveloping algebra and Harish-Chandra's homomorphism](g-k-modules-and-harish-chandra-homomorphism.md)
- [Smooth vectors and K-finite vectors of continuous representations](../../lie-and-topological-representations/smooth-and-k-finite-vectors.md)

## Proof depends on

- [SF-representations as non-degenerate Schwartz algebra modules](sf-representations-as-schwartz-algebra-modules.md)
- [Vector-valued integrals and distributions on Lie groups](../../lie-and-topological-representations/vector-valued-integrals-and-distributions-on-lie-groups.md)

## Expansion

- Define the maximal scale structure of a connected Lie group $G$: the class of $s_{\max}(g) = e^{d(g, 1)}$, where $d$ is the distance of a left-invariant Riemannian metric on $G$ (Bernstein and Krötz (2014), §2.1).
- Define an SF-representation of $G$: a representation $(\pi, E)$ on a Fréchet space whose topology is induced by countably many seminorms $p$ for which $G \times (E, p) \to (E, p)$ is continuous and $\lVert \pi(g) \rVert_p \le C s_{\max}(g)^N$ for some $C > 0$ and $N \in \mathbb{N}$, and such that $E$ equals its space of smooth vectors as topological vector spaces (Bernstein and Krötz (2014), Definitions 2.6 and 2.14).
- Define an SF-globalization of a Harish-Chandra module $V$: an SF-representation of $G$ whose $K$-finite vectors are smooth and form a $(\mathfrak{g}, K)$-module isomorphic to $V$ (Bernstein and Krötz (2014), §5.1).
- Prove that the action of $C_c^\infty(G)$ on an SF-representation of $G$ extends to a separately continuous action of $\mathcal{S}(G)$, so that SF-representations are among the smooth $\mathcal{S}(G)$-representations of Bernstein and Krötz's Proposition 11.2 (Bernstein and Krötz (2014), §11.1 and Proposition 2.20).
- Prove that for generators $v_1, \dots, v_k$ of $V$ the map $\mathcal{S}(G)^k \to V^\infty$, $(f_1, \dots, f_k) \mapsto \sum_j \Pi(f_j)v_j$, is a continuous $G$-equivariant surjection with closed kernel that identifies $V^\infty$ with the quotient (Bernstein and Krötz (2014), §6.1).
- Prove that restriction to $V$ is injective on the continuous $G$-equivariant linear maps $V^\infty \to E$ (stated without proof in Bernstein and Krötz (2014), proof of Proposition 11.2).
- Prove that for $w \in V$, a $K$-finite continuous linear form $\xi$ on $E$ and $\mu = \xi \circ T$, the distributions $\phi \mapsto \xi(\Pi(\phi)T(w))$ and $\phi \mapsto \mu(\Lambda(\phi)w)$ on $G$ are finite under the centre $\mathcal{Z}(\mathfrak{g})$ of the enveloping algebra and $K \times K$-finite (stated without proof in Bernstein and Krötz (2014), proof of Proposition 11.2).
- Prove that a [distribution](../../lie-and-topological-representations/vector-valued-integrals-and-distributions-on-lie-groups.md) on $G$ that is $\mathcal{Z}(\mathfrak{g})$-finite and $K \times K$-finite is given by an analytic function (stated without proof in Bernstein and Krötz (2014), proof of Proposition 11.2).
- Prove that an analytic function on $G$ is determined by its derivatives at the points of $K$ (stated without proof in Bernstein and Krötz (2014), proof of Proposition 11.2).

## Sources

- J. Bernstein and B. Krötz, "Smooth Fréchet globalizations of Harish-Chandra modules", Israel J. Math. 199 (2014), 45–111, arXiv:0812.1684 (version 3): §2.1, Definitions 2.6 and 2.14, Proposition 2.20, §5.1, §6.1, and §11.1 with Proposition 11.2 and its proof.
