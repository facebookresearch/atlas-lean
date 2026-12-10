# Coadjoint orbits and the Kirillov–Kostant–Souriau symplectic form

Every coadjoint orbit of a Lie group carries a canonical $G$-invariant symplectic form whose inclusion into the dual Lie algebra is an equivariant moment map.

Let $G$ be a Lie group with Lie algebra $\mathfrak g$ and coadjoint action $\operatorname{Ad}^* : G \to \operatorname{GL}(\mathfrak g^*)$, whose infinitesimal action is given for $f \in \mathfrak g^*$ and $\xi, \eta \in \mathfrak g$ by

$$
\langle \operatorname{ad}^*_\xi f, \eta \rangle = -\langle f, [\xi, \eta] \rangle.
$$

Let $\mathcal O = \operatorname{Ad}^*_G(f_0) \subset \mathfrak g^*$ be the coadjoint orbit through $f_0 \in \mathfrak g^*$, equipped with its immersed homogeneous manifold structure $G / G_{f_0}$.

At each $f \in \mathcal O$, tangent vectors take the form $\operatorname{ad}^*_\xi f$ ($\xi \in \mathfrak g$), and the bilinear pairing

$$
(\omega_{\mathrm{KKS}})_f(\operatorname{ad}^*_\xi f, \operatorname{ad}^*_\eta f) = \langle f, [\xi, \eta] \rangle
$$

is well defined (independent of the representatives $\xi, \eta$ modulo $\mathfrak g_f$), skew-symmetric, nondegenerate, closed, and $G$-invariant. Hence $(\mathcal O, \omega_{\mathrm{KKS}})$ is a symplectic manifold (in particular even-dimensional), and the inclusion $\iota : \mathcal O \hookrightarrow \mathfrak g^*$ is an equivariant moment map for the coadjoint $G$-action:

$$
(\omega_{\mathrm{KKS}})_f(\operatorname{ad}^*_\xi f, \operatorname{ad}^*_\eta f) = \langle f, [\xi, \eta] \rangle = \langle \operatorname{ad}^*_\eta f, \xi \rangle = d\langle \iota, \xi \rangle(\operatorname{ad}^*_\eta f).
$$

## Depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Hamiltonian Lie group actions and equivariant moment maps](hamiltonian-group-action-and-moment-map.md)
- [Lie Group](../../../lie-theory/lie-groups/lie-group/lie-group.md)

## Proof depends on

- [Hamiltonian Lie group actions and equivariant moment maps](hamiltonian-group-action-and-moment-map.md)
- [Lie Group](../../../lie-theory/lie-groups/lie-group/lie-group.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §5.2 (Coadjoint orbits and the KKS symplectic form).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), §21.5 and Homework 17 (Coadjoint orbits and the Kirillov–Kostant–Souriau symplectic form).
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in Mathematics 60, Springer, 1989, [doi:10.1007/978-1-4757-2063-1](https://doi.org/10.1007/978-1-4757-2063-1), Appendix 2 and Appendix 5 (Symplectic structure on coadjoint orbits).
