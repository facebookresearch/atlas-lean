# Liouville domains and Weinstein domains

A Liouville domain is a compact exact symplectic manifold with convex contact boundary, and a Weinstein domain further equips it with an exhausting Morse function for which the Liouville vector field is gradient-like, controlling its handlebody topology.

Let $W$ be a compact smooth $2n$-dimensional manifold with nonempty smooth boundary $\partial W$ ($n \ge 1$).

1. **Liouville domain:** A **Liouville domain** is a pair $(W, \lambda)$ where $\lambda \in \Omega^1(W)$ is a smooth $1$-form such that $\omega = d\lambda$ is symplectic on $W$ and the unique **Liouville vector field** $Z$ defined by $\iota_Z \omega = \lambda$ (hence $\mathcal L_Z \omega = \omega$) points strictly outward along $\partial W$. Consequently $\alpha = \lambda|_{\partial W}$ is a contact form on $\partial W$, and attaching the cylindrical end $([0, \infty) \times \partial W, d(e^t \alpha))$ yields the **Liouville completion** $\widehat W = W \cup_{\partial W} ([0, \infty) \times \partial W)$.

2. **Weinstein domain:** A **Weinstein domain** is a quadruple $(W, \omega, Z, \phi)$ where $(W, \lambda = \iota_Z\omega)$ is a Liouville domain and $\phi : W \to \mathbb R$ is a smooth Morse (or Morse–Bott) function that is constant and maximal on $\partial W$ (with $\partial W$ a regular level set) such that $Z$ is **gradient-like** for $\phi$: there exists a Riemannian metric $g$ on $W$ and a constant $\delta > 0$ satisfying

    $$
    d\phi(Z) \ge \delta\bigl(|Z|_g^2 + |d\phi|_g^2\bigr)
    $$

    everywhere on $W$. Every sublevel set $\{\phi \le c\}$ for a regular value $c$ is again a Weinstein domain.

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Symplectic vector fields and Cartan's magic formula](../linear-and-local-symplectic-geometry/symplectic-vector-field-and-cartan-formula.md)
- [Symplectization and contact-type hypersurfaces](symplectization-and-contact-type-hypersurfaces.md)
- [Is Morse Function](../../../differential-topology/morse-theory/is-morse-function.md)

## Proof depends on

- [Symplectization and contact-type hypersurfaces](symplectization-and-contact-type-hypersurfaces.md)

## Sources

- K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back: Symplectic Geometry of Affine Complex Manifolds*, AMS Colloquium Publications 59, American Mathematical Society, 2012, [doi:10.1090/coll/059](https://doi.org/10.1090/coll/059), Chapter 11, §11.1–11.2 (Liouville and Weinstein domains and manifolds).
- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109, Cambridge University Press, 2008, [doi:10.1017/CBO9780511611438](https://doi.org/10.1017/CBO9780511611438), §5.1–5.2 (Symplectic fillings and Liouville domains).
- A. Weinstein, *Contact surgery and symplectic handlebodies*, Hokkaido Math. J. 20 (1991), 241–251, [doi:10.14492/hokmj/1381413841](https://doi.org/10.14492/hokmj/1381413841).
