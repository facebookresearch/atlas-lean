# For a closed connected n-manifold M that is not R-orientable, $H_n(M; R) \to H_n(M, M - \{x\}; R)$ is injective with image the 2-torsion of R

Let $R$ be a commutative ring with identity and let $M$ be a closed connected $n$-manifold: a compact, connected Hausdorff space in which every point has an open neighbourhood homeomorphic to $\mathbb{R}^n$. Write $H_i(M; R) = H_i(M, \varnothing; R)$, and for $x \in M$ let $j_x\colon H_n(M; R) \to H_n(M, M \setminus \{x\}; R)$ be the homomorphism induced by the inclusion of pairs $(M, \varnothing) \to (M, M \setminus \{x\})$; its target is isomorphic to $R$. If $M$ is not $R$-orientable, then for every $x \in M$ the homomorphism $j_x$ is injective, and every $R$-module isomorphism $\varphi\colon H_n(M, M \setminus \{x\}; R) \to R$ carries its image onto $\{r \in R : 2r = 0\}$.

## Expansion

Missing proof prerequisite: two lifts of one map to a covering space that agree at one point of a connected domain agree everywhere (Hatcher, Proposition 1.34, p. 62); applied to sections of $M_R \to M$, it shows that over a connected manifold a section is determined by its value at one point. Also the canonical isomorphism $H_n(M, M \setminus \{x\}; R) \cong H_n(M, M \setminus \{x\}; \mathbb{Z}) \otimes R$, from the universal coefficient theorem for homology (Hatcher, Theorem 3A.3, p. 264), which describes $M_R$ through the orientation cover.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Closed manifold, not required to be connected](../../manifolds-geometric-topology/closed-topological-manifold.md)
- [Connected space](../../general-topology/connectedness/connected-space.md)
- [R-orientation of a topological manifold](homological-orientation.md)
- [Relative singular homology $H_n(X, A; G)$ of a pair of spaces with coefficients in an abelian group $G$: the homology of the chain complex $(C_n(X)/C_n(A)) \otimes G$](../homology-cohomology/singular-homology-theory/singular-homology/relative-homology-with-coefficients.md)
- [Homomorphisms $f_*\colon H_n(X, A; G) \to H_n(Y, B; G)$ induced on relative singular homology by a continuous map of pairs $f\colon (X, A) \to (Y, B)$](../homology-cohomology/singular-homology-theory/singular-homology/relative-homology-induced-homomorphism.md)
- [Local homology of a topological $n$-manifold $M$ at a point: $H_n(M, M - \{x\}; R)$ is a free $R$-module of rank one for every $x \in M$ and every commutative ring $R$ with identity](manifold-local-homology-rank-one.md)

## Proof depends on

- [For a compact subset $A$ of a topological $n$-manifold $M$ and a commutative ring $R$: $H_i(M, M - A; R) = 0$ for $i > n$, and a section of $M_R \to M$ determines a unique class in $H_n(M, M - A; R)$ restricting to it at each point of $A$](manifold-homology-relative-compact-set.md)
- [An R-orientation is a continuous section of $M_R \to M$ with generator values](orientation-is-section.md)
- [The projection $M_R \to M$ of local homology classes is a covering space](manifold-local-homology-covering-is-covering.md)
- [The orientation cover $\widetilde M \to M$ of a manifold is a two-sheeted covering space](orientation-cover/orientation-double-cover-is-covering.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition), [§3.3, Theorem 3.26(b), p. 236](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=245).
