# Contractibility of compatible almost complex structures

For any finite-dimensional real symplectic vector space, the space of compatible complex structures is nonempty and contractible, and the symplectic group deformation-retracts onto the unitary group.

Let $(V, \omega)$ be a $2n$-dimensional real symplectic vector space ($n \ge 1$).

1. Given any symmetric positive-definite inner product $g$ on $V$, let $A : V \to V$ be the unique invertible $g$-skew-adjoint operator satisfying $\omega(u, v) = g(Au, v)$ for all $u, v \in V$. Then $-A^2 = A^\top A$ is $g$-symmetric and strictly positive definite, its unique positive-definite square root $P = (-A^2)^{1/2}$ commutes with $A$, and $J_g = P^{-1} A$ belongs to $\mathcal J(V, \omega)$.
2. The polar-decomposition retraction $r : \operatorname{Inner}(V) \to \mathcal J(V, \omega)$, $g \mapsto J_g$, is continuous and satisfies $r(g_J) = J$ for every $J \in \mathcal J(V, \omega)$.
3. Because the cone $\operatorname{Inner}(V)$ of inner products on $V$ is convex and nonempty, $\mathcal J(V, \omega)$ is nonempty and contractible. The same holds for the space $\mathcal J_\tau(V, \omega)$ of $\omega$-tame complex structures.
4. For the standard symplectic form $\omega_0$ on $\mathbb R^{2n}$, polar decomposition yields a strong deformation retraction of $\operatorname{Sp}(2n, \mathbb R)$ onto the unitary subgroup $U(n) = \operatorname{Sp}(2n, \mathbb R) \cap O(2n)$.

## Depends on

- [Compatible and tame almost complex structures on a symplectic vector space](compatible-almost-complex-structure.md)
- [Linear Darboux theorem](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/exists-is-symplectic-basis.md)
- [Symplectic matrices have determinant one](../../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-special-matrices/determinant-of-symplectic-matrices/symplectic-matrix-det.md)

## Proof depends on

- [Compatible and tame almost complex structures on a symplectic vector space](compatible-almost-complex-structure.md)
- [Linear Darboux theorem](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/exists-is-symplectic-basis.md)
- [Symplectic matrices have determinant one](../../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-special-matrices/determinant-of-symplectic-matrices/symplectic-matrix-det.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §2.2 and §2.5 (Polar decomposition, $Sp(2n, \mathbb R) \simeq U(n)$, and contractibility of $\mathcal J(V, \omega)$).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), Proposition 12.3 and §12.3 (Contractibility of compatible complex structures).
