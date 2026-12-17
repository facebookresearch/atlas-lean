# For a closed connected n-manifold M that is not R-orientable, $H_n(M; R) \to H_n(M, M - \{x\}; R)$ is injective with image the 2-torsion of R

Let $R$ be a commutative ring with identity and let $M$ be a closed connected $n$-manifold: a compact, connected Hausdorff space in which every point has an open neighbourhood homeomorphic to $\mathbb{R}^n$. Write $H_i(M; R) = H_i(M, \varnothing; R)$, and for $x \in M$ let $j_x\colon H_n(M; R) \to H_n(M, M \setminus \{x\}; R)$ be the homomorphism induced by the inclusion of pairs $(M, \varnothing) \to (M, M \setminus \{x\})$; its target is isomorphic to $R$. If $M$ is not $R$-orientable, then for every $x \in M$ the homomorphism $j_x$ is injective, and every $R$-module isomorphism $\varphi\colon H_n(M, M \setminus \{x\}; R) \to R$ carries its image onto $\{r \in R : 2r = 0\}$.

## Expansion

- Prove that the sections of $M_R\to M$ form an $R$-module $\Gamma_R(M)$ under pointwise addition and scalar multiplication in the fibres $H_n(M,M\setminus\{x\};R)$ (stated without proof in Hatcher, 2002, §3.3, proof of Theorem 3.26, p. 236).
- Prove that for every $\alpha\in H_n(M;R)$ the map $x\mapsto j_x(\alpha)$ is a section of $M_R\to M$ (stated without proof in Hatcher, 2002, §3.3, proof of Theorem 3.26, p. 236).
- Prove that $\alpha\mapsto(x\mapsto j_x(\alpha))$ is an $R$-module homomorphism $H_n(M;R)\to\Gamma_R(M)$ (stated without proof in Hatcher, 2002, §3.3, proof of Theorem 3.26, p. 236).
- Prove that the homomorphism $H_n(M;R)\to\Gamma_R(M)$ is bijective ([For a compact subset $A$ of a topological $n$-manifold $M$ and a commutative ring $R$: $H_i(M, M - A; R) = 0$ for $i > n$, and a section of $M_R \to M$ determines a unique class in $H_n(M, M - A; R)$ restricting to it at each point of $A$](manifold-homology-relative-compact-set.md)).
- Prove that, $M$ being connected, two sections of $M_R\to M$ that agree at one point agree everywhere (stated without proof in Hatcher, 2002, §3.3, proof of Theorem 3.26, p. 236).
- Prove that for each $r\in R$ the points $\pm\mu_x\otimes r$ of $M_R$, for $x\in M$ and $\mu_x$ a generator of $H_n(M,M\setminus\{x\};\mathbb Z)$, form a subcovering space $M_r$, that $M_R$ is the union of the $M_r$, and that $M_r$ and $M_s$ are disjoint unless $s=\pm r$ (stated without proof in Hatcher, 2002, §3.3, structure of $M_R$, p. 235).
- Prove that each $M_r$ is open and closed in $M_R$ (not covered in Hatcher, 2002, §3.3, structure of $M_R$, p. 235).
- Prove that if $2r=0$ then $x\mapsto\mu_x\otimes r$ does not depend on the choice of generator $\mu_x$ and is a section of $M_R\to M$ (stated without proof in Hatcher, 2002, §3.3, structure of $M_R$, p. 235).
- Prove that $M$ is not orientable ([An orientable manifold is R-orientable for every commutative ring R](orientable-manifold-r-orientable.md)).
- Prove that $\widetilde M$ does not have two components, since $M$ is connected, nonempty (it is not $R$-orientable) and not orientable ([A nonempty connected manifold is orientable iff its orientation cover has two components](orientation-cover/orientable-iff-orientation-cover-two-components.md)).
- Prove that $\widetilde M$ has one or two components, being a two-sheeted covering space of the connected manifold $M$ (stated without proof in Hatcher, 2002, §3.3, proof of Proposition 3.25, p. 235).
- Prove that if $2r\ne0$ then $M_r\to M$ is isomorphic to the orientation cover $\widetilde M\to M$ (stated without proof in Hatcher, 2002, §3.3, structure of $M_R$, p. 235).
- Prove that a section of $M_R\to M$ takes all its values in a single $M_r$ (not covered in Hatcher, 2002, §3.3, p. 236).
- Prove that a connected two-sheeted covering space of $M$ has no section (not covered in Hatcher, 2002, §3.3, p. 236).

Missing proof prerequisite: two lifts of one map to a covering space that agree at one point of a connected domain agree everywhere (Hatcher, Proposition 1.34, p. 62); applied to sections of $M_R \to M$, it shows that over a connected manifold a section is determined by its value at one point. Also the canonical isomorphism $H_n(M, M \setminus \{x\}; R) \cong H_n(M, M \setminus \{x\}; \mathbb{Z}) \otimes R$, from the universal coefficient theorem for homology (Hatcher, Theorem 3A.3, p. 264), which describes $M_R$ through the orientation cover.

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
- [The orientation cover $\widetilde M \to M$ of a manifold is a two-sheeted covering space](orientation-cover/orientation-double-cover-is-covering.md)
- [A nonempty connected manifold is orientable iff its orientation cover has two components](orientation-cover/orientable-iff-orientation-cover-two-components.md)
- [An orientable manifold is R-orientable for every commutative ring R](orientable-manifold-r-orientable.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition), [§3.3, Theorem 3.26(b), p. 236](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=245).
