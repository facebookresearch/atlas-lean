# Linear Lagrangian branes on the symplectic $2$-torus

Linear Lagrangian branes on the area-$1$ symplectic $2$-torus $(T^2, \omega = dx \wedge dy)$ are closed geodesics of rational (or infinite) slope equipped with a real grading angle and a flat unitary local system, corresponding under mirror symmetry to stable vector bundles and skyscraper sheaves on the mirror elliptic curve.

Let $T^2 = \mathbb R^2 / \mathbb Z^2$ be equipped with the area-$1$ symplectic form $\omega = dx \wedge dy$, compatible complex structure $J_0(\partial_x) = \partial_y$ ($z = x + iy$), and complexified Kähler parameter $\tau = b + iA \in \mathbb H$ ($A = \int_{T^2} \omega = 1$ for the unit square, $q = e^{2\pi i \tau}$).

1. **Affine linear Lagrangians:** For any primitive integer vector $(p, r) \in \mathbb Z^2$ with $\gcd(p, r) = 1$ and $p \ge 0$ (taking $(0, 1)$ when $p = 0$), and any translation parameter $\alpha \in \mathbb R/\mathbb Z$, the image in $T^2 = \mathbb R^2/\mathbb Z^2$ of the affine line

$$
\widetilde L_{(p, r), \alpha} = \{(p t, r t + \alpha) : t \in \mathbb R\} \quad (p > 0), \qquad \text{or} \qquad \widetilde L_{(0, 1), \alpha} = \{(\alpha, t) : t \in \mathbb R\}
$$

is an embedded special Lagrangian circle $L_{(p, r), \alpha} \subset T^2$ of slope $r/p \in \mathbb Q \cup \{\infty\}$ and constant phase $\phi = \arg(p + ir) \in (-\pi/2, \pi/2]$.

2. **Brane data and intersections:** A **linear Lagrangian brane** equips $L = L_{(p, r), \alpha}$ with a real grading lift $\tilde\phi \in \mathbb R$ of $\phi/\pi$ and a flat rank-$m$ local system $(E, \nabla)$ (for rank $1$, a unitary holonomy $e^{2\pi i \beta} \in U(1)$ with $\beta \in \mathbb R/\mathbb Z$). Two linear Lagrangians of distinct primitive classes $(p_1, r_1)$ and $(p_2, r_2)$ intersect transversely in $|p_1 r_2 - r_1 p_2|$ points; because $\pi_2(T^2, L) = 0$ and no bigons exist between distinct lines in the universal cover $\mathbb R^2$, the Floer differential vanishes identically ($\mu^1 = 0$) on $CF^*(L_1, L_2)$.

3. **Mirror sheaf dictionary:** On the mirror elliptic curve $E_\tau = \mathbb C / (\mathbb Z + \tau \mathbb Z)$, a rank-$1$ linear brane $L_{(p, r), \alpha, \beta}$ with $p > 0$ corresponds to a stable vector bundle of rank $p$ and degree $r$ (in particular, slope $0$ to $\mathcal O_{E_\tau}$ and slope $1$ to $\mathcal O_{E_\tau}(1)$), while a vertical brane $L_{(0, 1), \alpha, \beta}$ of slope $\infty$ corresponds to the skyscraper sheaf $\mathcal O_{x_0}$ at $x_0 = \alpha\tau + \beta \in E_\tau$.

## Depends on

- [Lagrangian submanifolds and graphs of symplectomorphisms](../linear-and-local-symplectic-geometry/lagrangian-submanifold.md)
- [Lagrangian Grassmannian and the Maslov index](../linear-and-local-symplectic-geometry/lagrangian-grassmannian-and-maslov-index.md)
- [Is Add Quotient Covering Map mk](../../../complex-geometry/complex-tori-as-complex-manifolds/is-add-quotient-covering-map-mk.md)
- [Novikov rings, valuation convergence, and non-exact Fukaya weighting](novikov-ring-and-non-exact-fukaya-weighting.md)

## Proof depends on

- [Lagrangian submanifolds and graphs of symplectomorphisms](../linear-and-local-symplectic-geometry/lagrangian-submanifold.md)
- [Lagrangian Grassmannian and the Maslov index](../linear-and-local-symplectic-geometry/lagrangian-grassmannian-and-maslov-index.md)
- [Is Add Quotient Covering Map mk](../../../complex-geometry/complex-tori-as-complex-manifolds/is-add-quotient-covering-map-mk.md)

## Sources

- A. Polishchuk and E. Zaslow, *Categorical mirror symmetry: the elliptic curve*, Adv. Theor. Math. Phys. 2 (1998), 443–470, §2.1–2.2 and §4, [doi:10.4310/ATMP.1998.v2.n2.a9](https://doi.org/10.4310/ATMP.1998.v2.n2.a9).
- A. Polishchuk, *Massey and Fukaya products on elliptic curves*, Adv. Theor. Math. Phys. 4 (2000), 1187–1207, §4.2, [doi:10.4310/atmp.2000.v4.n6.a1](https://doi.org/10.4310/atmp.2000.v4.n6.a1).
