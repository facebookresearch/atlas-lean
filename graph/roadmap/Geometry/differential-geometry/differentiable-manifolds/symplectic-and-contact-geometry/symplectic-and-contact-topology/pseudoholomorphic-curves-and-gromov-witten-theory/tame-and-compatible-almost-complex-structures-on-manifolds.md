# Global tame and compatible almost complex structures on symplectic manifolds

Every symplectic manifold admits smooth compatible almost complex structures, and the spaces of compatible and tame almost complex structures are contractible, yielding well-defined Chern classes of the tangent bundle.

Let $(M, \omega)$ be a smooth $2n$-dimensional symplectic manifold ($n \ge 1$). A smooth **almost complex structure** on $M$ is a smooth vector-bundle endomorphism $J : TM \to TM$ satisfying $J_p^2 = -\operatorname{id}_{T_p M}$ at every $p \in M$. It is **$\omega$-tame** if $\omega_p(v, J_p v) > 0$ for all $p \in M$ and nonzero $v \in T_p M$, and **$\omega$-compatible** if in addition $\omega_p(J_p u, J_p v) = \omega_p(u, v)$ for all $u, v \in T_p M$, in which case $g_J(u, v) = \omega(u, Jv)$ is a Riemannian metric on $M$.

1. The spaces $\mathcal J(M, \omega)$ of smooth $\omega$-compatible almost complex structures and $\mathcal J_\tau(M, \omega)$ of smooth $\omega$-tame almost complex structures are nonempty and contractible (in the $C^\infty$ topology).

2. Because $\mathcal J(M, \omega)$ is path-connected, the complex vector bundle $(TM, J)$ is unique up to complex vector-bundle isomorphism, so the **Chern classes** $c_k(M, \omega) = c_k(TM, J) \in H^{2k}(M; \mathbb Z)$ ($k = 1, \dots, n$) depend only on the symplectic deformation class of $\omega$.

## Depends on

- [Compatible and tame almost complex structures on a symplectic vector space](../linear-and-local-symplectic-geometry/compatible-almost-complex-structure.md)
- [Contractibility of compatible almost complex structures](../linear-and-local-symplectic-geometry/contractibility-of-compatible-almost-complex-structures.md)
- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Almost complex structure on a subset of $\mathbb{R}^{2n}$](../../../complex-geometry/newlander-nirenberg-theorem/is-almost-complex-on.md)

## Proof depends on

- [Contractibility of compatible almost complex structures](../linear-and-local-symplectic-geometry/contractibility-of-compatible-almost-complex-structures.md)
- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §4.1 (Contractibility of $\mathcal J(M, \omega)$ and Chern classes).
- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, [doi:10.1090/coll/052](https://doi.org/10.1090/coll/052), §1.1 (Tame and compatible almost complex structures on symplectic manifolds).
