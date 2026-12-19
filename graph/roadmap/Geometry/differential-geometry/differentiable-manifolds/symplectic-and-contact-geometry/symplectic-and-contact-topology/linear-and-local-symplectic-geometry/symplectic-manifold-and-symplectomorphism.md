# Symplectic manifold and symplectomorphism

A symplectic manifold is a smooth manifold equipped with a closed nondegenerate differential two-form, which forces even dimension and induces a canonical volume form preserved by every symplectomorphism.

Let $M$ be a Hausdorff, second-countable smooth ($C^\infty$) manifold without boundary of finite dimension.

- A **symplectic form** on $M$ is a smooth alternating $2$-form $\omega \in \Omega^2(M)$ that is closed ($d\omega = 0$) and pointwise nondegenerate: for every $p \in M$ and nonzero $v \in T_p M$, there exists $w \in T_p M$ with $\omega_p(v, w) \neq 0$. The pair $(M, \omega)$ is a **symplectic manifold**.
- Pointwise nondegeneracy implies $\dim M = 2n$ for an integer $n \ge 0$ (nontrivial for $n \ge 1$), and the **Liouville volume form**

    $$
    \operatorname{vol}_\omega = \frac{\omega^n}{n!}
    $$

    is nowhere vanishing, so every symplectic manifold is canonically oriented.
- A smooth map $\varphi : (M_1, \omega_1) \to (M_2, \omega_2)$ is a **symplectic map** if $\varphi^*\omega_2 = \omega_1$; it is a **symplectic embedding** if it is also a smooth embedding, and a **symplectomorphism** if it is a diffeomorphism. The symplectomorphisms of $(M, \omega)$ form a group $\operatorname{Symp}(M, \omega)$, every element of which preserves $\operatorname{vol}_\omega$.

## Depends on

- [Symplectic 2-form fields](../../darboux-s-theorem/is-symplectic-on.md)
- [Two-forms as fields of bilinear forms](../../weinstein-conjecture/two-form.md)
- [Even finrank](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/even-finrank.md)
- [Symplectic matrices have determinant one](../../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-special-matrices/determinant-of-symplectic-matrices/symplectic-matrix-det.md)

## Proof depends on

- [Symplectic 2-form fields](../../darboux-s-theorem/is-symplectic-on.md)
- [Even finrank](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/even-finrank.md)
- [Symplectic matrices have determinant one](../../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-special-matrices/determinant-of-symplectic-matrices/symplectic-matrix-det.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.1 (Symplectic manifolds and symplectomorphisms, pp. 87–95).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), §1.2 and §3.1 (Symplectic manifolds and volume preservation).
