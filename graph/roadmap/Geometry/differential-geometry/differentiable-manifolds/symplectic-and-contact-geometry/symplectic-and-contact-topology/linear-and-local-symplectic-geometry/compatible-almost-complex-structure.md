# Compatible and tame almost complex structures on a symplectic vector space

An almost complex structure on a real symplectic vector space is compatible with the symplectic form when pairing vectors through it defines a symmetric positive-definite inner product.

Let $(V, \omega)$ be a finite-dimensional real symplectic vector space, so $\dim_{\mathbb R} V = 2n$ with $n \ge 1$ and $\omega : V \times V \to \mathbb R$ is a nondegenerate alternating bilinear form. Let $J : V \to V$ be a real-linear endomorphism with $J^2 = -\operatorname{id}_V$.

- $J$ is **$\omega$-tame** if $\omega(v, Jv) > 0$ for every nonzero $v \in V$.
- $J$ is **$\omega$-compatible** if it is $\omega$-tame and preserves $\omega$, meaning $\omega(Ju, Jv) = \omega(u, v)$ for all $u, v \in V$.

When $J$ is $\omega$-compatible, the bilinear form

$$
g_J(u, v) = \omega(u, Jv)
$$

is symmetric and positive definite on $V$, and $h_J(u, v) = g_J(u, v) - i\omega(u, v)$ is a Hermitian inner product for the complex vector space structure induced by $J$. Denote by $\mathcal J(V, \omega)$ the space of all $\omega$-compatible complex structures on $V$ and by $\mathcal J_\tau(V, \omega)$ the open subset of $\omega$-tame complex structures, with the subspace topology from $\operatorname{End}_{\mathbb R}(V)$.

## Depends on

- [Is Symplectic Basis](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/is-symplectic-basis.md)
- [Almost Complex Structure](../../../complex-geometry/almost-complex-structures-on-vector-spaces/almost-complex-structure.md)

## Proof depends on

- [Is Symplectic Basis](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/is-symplectic-basis.md)
- [Almost Complex Structure](../../../complex-geometry/almost-complex-structures-on-vector-spaces/almost-complex-structure.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §2.5 (Compatible almost complex structures, pp. 62–66).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), §12.3 and §13.2 (Compatible triples on a symplectic vector space).
