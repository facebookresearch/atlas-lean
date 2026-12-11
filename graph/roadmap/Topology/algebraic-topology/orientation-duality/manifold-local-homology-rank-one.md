# Local homology of a topological $n$-manifold $M$ at a point: $H_n(M, M - \{x\}; R)$ is a free $R$-module of rank one for every $x \in M$ and every commutative ring $R$ with identity

Let $R$ be a commutative ring with identity and let $M$ be a topological $n$-manifold ($n \ge 0$). For every point $x \in M$, the relative singular homology module $H_n(M, M \setminus \{x\}; R)$ with coefficients in $R$ is a free $R$-module of rank one, that is, isomorphic to $R$ as an $R$-module.

## Proof sketch

Choose an open neighborhood $U$ of $x$ with a homeomorphism $U \cong \mathbb{R}^n$ sending $x$ to $0$. Since $M$ is Hausdorff, $M \setminus \{x\}$ is open and contains the closed set $M \setminus U$, so excision gives $H_n(M, M \setminus \{x\}; R) \cong H_n(\mathbb{R}^n, \mathbb{R}^n \setminus \{0\}; R)$. For $n = 0$ this is $H_0$ of a point, which is $R$. For $n \ge 1$, apply the long exact sequence of the pair $(\mathbb{R}^n, \mathbb{R}^n \setminus \{0\})$ with coefficients in $R$, together with the vanishing of the reduced homology of the contractible space $\mathbb{R}^n$. This identifies the group with $\tilde H_{n-1}(\mathbb{R}^n \setminus \{0\}; R)$. The space $\mathbb{R}^n \setminus \{0\}$ deformation retracts onto $S^{n-1}$, so homotopy invariance and the homology of spheres give $\tilde H_{n-1}(S^{n-1}; R) \cong R$.

## Expansion

A good expansion of this node links each result it uses: Relative singular homology $H_n(X, A; G)$ of a pair of spaces with coefficients in an abelian group $G$: the homology of the chain complex $(C_n(X)/C_n(A)) \otimes G$; A contractible space has trivial reduced homology with coefficients in any abelian group G; Reduced singular homology of spheres with coefficients in an abelian group $G$: $\tilde H_i(S^k; G) \cong G$ for $i = k$ and $0$ otherwise; Homotopy invariance of reduced singular homology with coefficients in an abelian group $G$: homotopic maps induce the same homomorphisms on $\tilde H_n(-; G)$, so a homotopy equivalence induces isomorphisms $\tilde H_n(X; G) \cong \tilde H_n(Y; G)$; The inclusion $S^{n-1} \hookrightarrow \mathbb{R}^n \setminus \{0\}$ is a homotopy equivalence, with homotopy inverse the radial retraction $x \mapsto x/\|x\|$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Topological manifold](../../manifolds-geometric-topology/topological-manifold.md)

## Proof depends on

- [Long exact sequence of a pair in homology with coefficients in an abelian group G: ⋯ → H_n(A; G) → H_n(X; G) → H_n(X, A; G) → H_{n−1}(A; G) → ⋯](../homology-cohomology/singular-homology/homology-les-pair-coefficients.md)
- [Excision in relative singular homology](../homology-cohomology/excision.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
