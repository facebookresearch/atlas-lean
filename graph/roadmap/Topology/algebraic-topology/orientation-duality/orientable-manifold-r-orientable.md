# An orientable manifold is R-orientable for every commutative ring R

Let $M$ be an $n$-manifold (a Hausdorff space in which every point has an open neighbourhood homeomorphic to $\mathbb{R}^n$) that is orientable, that is, $\mathbb{Z}$-orientable. Then $M$ is $R$-orientable for every commutative ring $R$ with identity.

## Expansion

Missing proof prerequisite: the canonical isomorphism $H_n(M, M \setminus \{x\}; R) \cong H_n(M, M \setminus \{x\}; \mathbb{Z}) \otimes R$, from the universal coefficient theorem for homology (Hatcher, Theorem 3A.3, p. 264), which describes $M_R$ through the orientation cover.

- Prove that for every point $x \in M$, there is a canonical isomorphism $H_n(M, M\setminus\{x\}; R) \cong H_n(M, M\setminus\{x\}) \otimes R$ (stated without proof in Hatcher, 2002, §3.3, p. 235).
- Prove that under this identification the classes $\pm\mu_x \otimes 1$, for $x \in M$ and $\mu_x$ a generator of $H_n(M, M\setminus\{x\})$, form a subcovering space $M_1$ of [The space $M_R$ of local homology classes of a manifold, with its projection to $M$](manifold-local-homology-covering-space.md), which is a copy of $M$ when $2 = 0$ in $R$ and is isomorphic to the two-sheeted [orientation cover](orientation-cover/orientation-double-cover-is-covering.md) otherwise (stated without proof in Hatcher, 2002, §3.3, p. 235).

## Depends on

- [Hausdorff space](../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Homeomorphism](../../topological-spaces/homeomorphism.md)
- [R-orientation of a topological manifold](homological-orientation.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

- [An R-orientation is a continuous section of $M_R \to M$ with generator values](orientation-is-section.md)
- [Local homology of a topological $n$-manifold $M$ at a point: $H_n(M, M - \{x\}; R)$ is a free $R$-module of rank one for every $x \in M$ and every commutative ring $R$ with identity](manifold-local-homology-rank-one.md)
- [The space $M_R$ of local homology classes of a manifold, with its projection to $M$](manifold-local-homology-covering-space.md)
- [The orientation cover $\widetilde M \to M$ of a manifold is a two-sheeted covering space](orientation-cover/orientation-double-cover-is-covering.md)
- [Universal coefficient theorem for homology of pairs](universal-coefficient-homology-pairs.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition), [§3.3, R-orientability of orientable and nonorientable manifolds, p. 235](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=244).
- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition, file dated 2022-10-26, read in the [Internet Archive capture of 19 November 2026](https://web.archive.org/web/20261119151915/https://pi.math.cornell.edu/~hatcher/AT/AT.pdf) of the author's file; PDF SHA-256 `bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618`), §3.3, R-orientability of manifolds, p. 235.
