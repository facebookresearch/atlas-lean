# Symplectic capacity axioms

A symplectic capacity assigns to every $2n$-dimensional symplectic manifold a nonnegative real number or infinity that is monotone under symplectic embeddings, scales linearly with the symplectic form, and separates the unit ball from the unit cylinder.

Fix an integer $n \ge 1$ and equip $\mathbb R^{2n}$ with the standard symplectic form $\omega_0 = \sum_{j=1}^n dx_j \wedge dy_j$. For $r > 0$, let $B^{2n}(r) = \{z \in \mathbb R^{2n} : |z| < r\}$ be the open ball of radius $r$ and let $Z^{2n}(r) = B^2(r) \times \mathbb R^{2n-2}$ be the symplectic cylinder of radius $r$.

A **symplectic capacity** on the class $\mathcal S_{2n}$ of $2n$-dimensional symplectic manifolds (possibly with boundary) is a map $c : \mathcal S_{2n} \to [0, \infty]$ satisfying:

1. **Monotonicity:** If there exists a symplectic embedding $(M_1, \omega_1) \hookrightarrow (M_2, \omega_2)$ (codimension $0$), then $c(M_1, \omega_1) \le c(M_2, \omega_2)$.

2. **Conformality:** For every nonzero real scalar $\alpha \in \mathbb R \setminus \{0\}$,

    $$
    c(M, \alpha \omega) = |\alpha|\, c(M, \omega).
    $$

3. **Nontriviality:** $c(B^{2n}(1), \omega_0) > 0$ and $c(Z^{2n}(1), \omega_0) < \infty$.

A symplectic capacity is **normalized** if $c(B^{2n}(1), \omega_0) = c(Z^{2n}(1), \omega_0) = \pi$; by conformality, any normalized capacity obeys $c(B^{2n}(r), \omega_0) = c(Z^{2n}(r), \omega_0) = \pi r^2$ for all $r > 0$. Existence of any normalized capacity immediately forbids symplectic embeddings $B^{2n}(r) \hookrightarrow Z^{2n}(R)$ whenever $r > R > 0$.

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Standard Symplectic Form](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/standard-symplectic-form.md)

## Proof depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Standard Symplectic Form](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/standard-symplectic-form.md)

## Sources

- I. Ekeland and H. Hofer, *Symplectic topology and Hamiltonian dynamics*, Math. Z. 200 (1989), 355–378, [doi:10.1007/BF01215653](https://doi.org/10.1007/BF01215653).
- H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994, [doi:10.1007/978-3-0348-8540-9](https://doi.org/10.1007/978-3-0348-8540-9), Chapter 2, §2.1 (Definition of symplectic capacities).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §12.1 (Symplectic capacities).
