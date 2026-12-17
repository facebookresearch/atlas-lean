# Explicit volume-preserving embedding of $B^4(2)$ into $Z^4(1)$

On $(\mathbb R^4, \omega_0)$, the $4$-ball $B^4(r)$ has finite volume $(\pi^2/2) r^4$ while $Z^4(R)$ has infinite volume, and an explicit determinant-$1$ linear squeezing map embeds $B^4(2)$ into $Z^4(1)$ while failing to preserve $\omega_0$.

On $\mathbb R^4$ with coordinates $(x_1, y_1, x_2, y_2)$ and standard symplectic form $\omega_0 = dx_1 \wedge dy_1 + dx_2 \wedge dy_2$, the Liouville volume form is $\frac{1}{2}\omega_0^2 = dx_1 \wedge dy_1 \wedge dx_2 \wedge dy_2$. For any $r > 0$ and $R > 0$:

1. **Volumes:** The open $4$-ball $B^4(r) = \{x_1^2 + y_1^2 + x_2^2 + y_2^2 < r^2\}$ has finite $4$-dimensional volume

    $$
    \operatorname{Vol}(B^4(r)) = \int_{B^4(r)} \frac{\omega_0^2}{2} = \frac{\pi^2}{2}\, r^4
    $$

    (giving $\operatorname{Vol}(B^4(2)) = 8\pi^2$), whereas the symplectic cylinder $Z^4(R) = B^2(R) \times \mathbb R^2 = \{x_1^2 + y_1^2 < R^2\}$ has infinite volume: $\operatorname{Vol}(Z^4(R)) = \infty$.

2. **Explicit volume-preserving linear embedding:** Define the linear map $L_{r,R} : \mathbb R^4 \to \mathbb R^4$ by

    $$
    L_{r,R}(x_1, y_1, x_2, y_2) = \left(\frac{R}{r}\,x_1,\; \frac{R}{r}\,y_1,\; \frac{r}{R}\,x_2,\; \frac{r}{R}\,y_2\right).
    $$

    In particular, for $r = 2 > R = 1$,

    $$
    L_{2,1}(x_1, y_1, x_2, y_2) = \left(\frac{1}{2}x_1,\; \frac{1}{2}y_1,\; 2x_2,\; 2y_2\right).
    $$

    Then:

    - $\det(L_{r,R}) = (R/r)^2 (r/R)^2 = 1$, so $L_{r,R}$ is a volume-preserving orientation-preserving linear diffeomorphism of $\mathbb R^4$;
    - for every $(x_1, y_1, x_2, y_2) \in B^4(r)$,

    $$
    \left(\frac{R}{r}\,x_1\right)^2 + \left(\frac{R}{r}\,y_1\right)^2 = \frac{R^2}{r^2}(x_1^2 + y_1^2) \le \frac{R^2}{r^2}(x_1^2 + y_1^2 + x_2^2 + y_2^2) < R^2,
    $$

    so $L_{r,R}(B^4(r)) \subset Z^4(R)$ (and specifically $L_{2,1}(B^4(2)) \subset Z^4(1)$);
    - the pullback symplectic form is

    $$
    L_{r,R}^*\omega_0 = \frac{R^2}{r^2}\,dx_1 \wedge dy_1 + \frac{r^2}{R^2}\,dx_2 \wedge dy_2
    $$

    (for $r = 2, R = 1$: $\frac{1}{4}\,dx_1 \wedge dy_1 + 4\,dx_2 \wedge dy_2 \neq \omega_0$), so $L_{r,R}$ is symplectic if and only if $r = R$.

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Standard Symplectic Form](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/standard-symplectic-form.md)
- [Symplectic matrices have determinant one](../../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-special-matrices/determinant-of-symplectic-matrices/symplectic-matrix-det.md)

## Proof depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Standard Symplectic Form](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/standard-symplectic-form.md)
- [Symplectic matrices have determinant one](../../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-special-matrices/determinant-of-symplectic-matrices/symplectic-matrix-det.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), Chapter 1, §1.1 and Chapter 12, §12.1 (Symplectic versus volume-preserving embeddings of $B^4(r)$ into $Z^4(R)$).
- H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994, [doi:10.1007/978-3-0348-8540-9](https://doi.org/10.1007/978-3-0348-8540-9), Chapter 2, §2.1 (Volume preservation versus symplectic squeezing).
