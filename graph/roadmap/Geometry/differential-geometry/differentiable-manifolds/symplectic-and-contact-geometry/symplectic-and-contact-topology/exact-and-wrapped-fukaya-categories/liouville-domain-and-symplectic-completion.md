# Liouville domains and symplectic completion

A Liouville domain is a compact exact symplectic manifold whose Liouville vector field points strictly outward along its boundary, allowing canonical attachment of a cylindrical symplectization end to form a complete Liouville manifold.

Let $W$ be a compact smooth $2n$-dimensional manifold ($n \ge 1$) with nonempty smooth boundary $\partial W$.

1. **Liouville domain:** A **Liouville domain** is a pair $(W, \lambda)$ where $\lambda \in \Omega^1(W)$ is a smooth $1$-form such that $\omega = d\lambda$ is a symplectic form on $W$ and the unique **Liouville vector field** $Z$ defined by $\iota_Z \omega = \lambda$ (which satisfies $\mathcal L_Z \omega = \omega$ by Cartan's magic formula) is everywhere strictly outward-pointing along $\partial W$. Consequently, $\alpha = \lambda|_{\partial W}$ is a contact form on $\partial W$ with Reeb vector field $R_\alpha$ satisfying $\alpha(R_\alpha) = 1$ and $\iota_{R_\alpha} d\alpha = 0$.

2. **Symplectic completion:** Flowing backward along $Z$ identifies a collar neighborhood of $\partial W$ in $W$ with $((1 - \varepsilon, 1] \times \partial W, r\alpha)$. Attaching the positive cylindrical end $[1, \infty) \times \partial W$ produces the **symplectic completion** (finite-type Liouville manifold)

$$
\widehat W = W \cup_{\partial W} \bigl([1, \infty) \times \partial W\bigr), \qquad \widehat\lambda|_{[1,\infty) \times \partial W} = r\alpha, \qquad \widehat\omega = d\widehat\lambda,
$$

on which the extended Liouville flow $\psi^\rho$ ($\rho > 0$, acting as $(r, y) \mapsto (\rho r, y)$ on the cylindrical end) is complete and satisfies $(\psi^\rho)^*\widehat\lambda = \rho \widehat\lambda$.

3. **Cylindrical almost complex structures:** A compatible almost complex structure $J$ on $(\widehat W, \widehat\omega)$ is of **contact type** (or **cylindrical at infinity**) if on $[r_0, \infty) \times \partial W$ for some $r_0 \ge 1$, it preserves $\ker(\alpha)$ and satisfies $\widehat\lambda \circ J = dr$ (equivalently, $J(Z) = R_\alpha$, i.e. $J(\partial_r) = R_\alpha / r$).

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Symplectic vector fields and Cartan's magic formula](../linear-and-local-symplectic-geometry/symplectic-vector-field-and-cartan-formula.md)
- [Compatible and tame almost complex structures on a symplectic vector space](../linear-and-local-symplectic-geometry/compatible-almost-complex-structure.md)
- [Reeb vector fields](../../weinstein-conjecture/is-reeb-vector-field.md)

## Proof depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Symplectic vector fields and Cartan's magic formula](../linear-and-local-symplectic-geometry/symplectic-vector-field-and-cartan-formula.md)
- [Reeb vector fields](../../weinstein-conjecture/is-reeb-vector-field.md)

## Sources

- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, §7a (Exact symplectic manifolds with contact type boundary), [doi:10.4171/063](https://doi.org/10.4171/063).
- M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol. 14 (2010), 627–718, §2, [doi:10.2140/gt.2010.14.627](https://doi.org/10.2140/gt.2010.14.627).
- K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59, 2012, §11.1, [doi:10.1090/coll/059](https://doi.org/10.1090/coll/059).
