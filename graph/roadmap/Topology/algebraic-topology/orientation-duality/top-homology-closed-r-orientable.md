# For a closed connected R-orientable n-manifold M, $H_n(M; R) \to H_n(M, M - \{x\}; R)$ is an isomorphism

Let $R$ be a commutative ring with identity and let $M$ be a closed connected $n$-manifold: a compact, connected Hausdorff space in which every point has an open neighbourhood homeomorphic to $\mathbb{R}^n$. Write $H_i(M; R) = H_i(M, \varnothing; R)$, and for $x \in M$ let $j_x\colon H_n(M; R) \to H_n(M, M \setminus \{x\}; R)$ be the homomorphism induced by the inclusion of pairs $(M, \varnothing) \to (M, M \setminus \{x\})$; its target is isomorphic to $R$. If $M$ is $R$-orientable, then $j_x$ is an isomorphism of $R$-modules for every $x \in M$.

## Expansion

- Prove that the sections of $M_R\to M$ form an $R$-module $\Gamma_R(M)$ under pointwise addition and scalar multiplication in the fibres $H_n(M,M\setminus\{x\};R)$ (stated without proof in Hatcher, 2002, §3.3, proof of Theorem 3.26, p. 236).
- Prove that for every $\alpha\in H_n(M;R)$ the map $x\mapsto j_x(\alpha)$ is a section of $M_R\to M$ (stated without proof in Hatcher, 2002, §3.3, proof of Theorem 3.26, p. 236).
- Prove that $\alpha\mapsto(x\mapsto j_x(\alpha))$ is an $R$-module homomorphism $H_n(M;R)\to\Gamma_R(M)$ (stated without proof in Hatcher, 2002, §3.3, proof of Theorem 3.26, p. 236).
- Prove that the homomorphism $H_n(M;R)\to\Gamma_R(M)$ is bijective ([For a compact subset $A$ of a topological $n$-manifold $M$ and a commutative ring $R$: $H_i(M, M - A; R) = 0$ for $i > n$, and a section of $M_R \to M$ determines a unique class in $H_n(M, M - A; R)$ restricting to it at each point of $A$](manifold-homology-relative-compact-set.md)).
- Prove that, $M$ being connected, two sections of $M_R\to M$ that agree at one point agree everywhere (stated without proof in Hatcher, 2002, §3.3, proof of Theorem 3.26, p. 236).
- Prove that if $x\mapsto\mu_x$ is an $R$-orientation of $M$, then every element of $H_n(M,M\setminus\{x\};R)$ is $c\,\mu_x$ for some $c\in R$ (Hatcher, 2002, §3.3, definition of an $R$-orientation, p. 235).
- Prove that if $x\mapsto\mu_x$ is an $R$-orientation of $M$, then for every $c\in R$ the map $y\mapsto c\,\mu_y$ is a section of $M_R\to M$ (stated without proof in Hatcher, 2002, §3.3, structure of $M_R$, p. 235, and proof of Theorem 3.26, p. 236).

Missing proof prerequisite: two lifts of one map to a covering space that agree at one point of a connected domain agree everywhere (Hatcher, Proposition 1.34, p. 62); applied to sections of $M_R \to M$, it shows that over a connected manifold a section is determined by its value at one point.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Closed manifold, not required to be connected](../../manifolds-geometric-topology/closed-topological-manifold.md)
- [Connected space](../../general-topology/connectedness/connected-space.md)
- [R-orientation of a topological manifold](homological-orientation.md)
- [Relative singular homology $H_n(X, A; G)$ of a pair of spaces with coefficients in an abelian group $G$: the homology of the chain complex $(C_n(X)/C_n(A)) \otimes G$](../homology-cohomology/singular-homology/relative-homology-with-coefficients.md)
- [Homomorphisms $f_*\colon H_n(X, A; G) \to H_n(Y, B; G)$ induced on relative singular homology by a continuous map of pairs $f\colon (X, A) \to (Y, B)$](../homology-cohomology/singular-homology/relative-homology-induced-homomorphism.md)
- [Local homology of a topological $n$-manifold $M$ at a point: $H_n(M, M - \{x\}; R)$ is a free $R$-module of rank one for every $x \in M$ and every commutative ring $R$ with identity](manifold-local-homology-rank-one.md)

## Proof depends on

- [For a compact subset $A$ of a topological $n$-manifold $M$ and a commutative ring $R$: $H_i(M, M - A; R) = 0$ for $i > n$, and a section of $M_R \to M$ determines a unique class in $H_n(M, M - A; R)$ restricting to it at each point of $A$](manifold-homology-relative-compact-set.md)
- [An R-orientation is a continuous section of $M_R \to M$ with generator values](orientation-is-section.md)
- [The projection $M_R \to M$ of local homology classes is a covering space](manifold-local-homology-covering-is-covering.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition), [§3.3, Theorem 3.26(a), p. 236](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=245).
