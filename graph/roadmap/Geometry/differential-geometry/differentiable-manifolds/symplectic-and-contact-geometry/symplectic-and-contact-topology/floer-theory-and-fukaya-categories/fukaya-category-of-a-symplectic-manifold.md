# The Fukaya $A_\infty$-category of a symplectic manifold

The Fukaya category of a symplectic manifold is a cohomologically unital $A_\infty$-category whose objects are decorated Lagrangian submanifolds, whose morphism complexes are Lagrangian Floer cochain groups, and whose higher operations count rigid pseudoholomorphic polygons.

Let $(M, \omega)$ be a $2n$-dimensional symplectic manifold ($n \ge 1$) in the exact (Liouville domain with $2c_1(M) = 0$) or closed monotone / unobstructed setting over a field $\mathbb K$ (or the universal Novikov field $\Lambda$).

1. **Objects (Lagrangian branes):** Closed embedded Lagrangian submanifolds $L \subset (M, \omega)$ equipped with brane data — an unobstructedness condition (exactness, monotonicity with fixed $\mathfrak m_0$, or a bounding cochain), a grading (a lift of the squared phase map $L \to \Lambda(n) \to S^1$ to $\mathbb R$, giving a $\mathbb Z$-grading when $2c_1(M) = 0$ and the Maslov class $\mu_L = 0$), and a spin (or relative pin) structure orienting the moduli spaces of holomorphic disks.

2. **Morphisms and higher products:** For a transverse tuple of branes $(L_0, \dots, L_d)$, the morphism complex is the Floer cochain space $CF^*(L_{i-1}, L_i)$ (perturbed by a consistent choice of Hamiltonian perturbations when $L_{i-1}$ and $L_i$ are not transverse), and the multilinear operation

    $$
    \mu^d : CF^*(L_{d-1}, L_d) \otimes \cdots \otimes CF^*(L_0, L_1) \to CF^*(L_0, L_d)[2 - d]
    $$

    counts isolated perturbed $J$-holomorphic $(d+1)$-gons $u : D^2 \setminus \{\zeta_0, \dots, \zeta_d\} \to M$ with boundary arcs mapped to $L_0, \dots, L_d$ and strip-like ends converging to intersection generators $x_1, \dots, x_d$ (inputs) and $x_0$ (output), weighted by signs and $T^{\int u^*\omega}$.

3. **Stasheff relations and cohomological unitality:** The codimension-$1$ boundary strata of $1$-dimensional moduli spaces of holomorphic $(d+1)$-gons mirror the facets of the Stasheff associahedron $K_d$ (dimension $d - 2$), yielding the $A_\infty$-relations; counting once-punctured disks defines cohomological units, making $\mathcal F(M, \omega)$ a cohomologically unital $A_\infty$-category.

## Depends on


- [Lagrangian Grassmannian and the Maslov index](../linear-and-local-symplectic-geometry/lagrangian-grassmannian-and-maslov-index.md)
- [Lagrangian submanifolds and graphs of symplectomorphisms](../linear-and-local-symplectic-geometry/lagrangian-submanifold.md)
- [Novikov rings and Novikov fields in symplectic topology](novikov-rings-and-novikov-fields.md)
- [Lagrangian intersection Floer homology](lagrangian-intersection-floer-homology.md)
- [$A_\infty$-algebras and $A_\infty$-categories](a-infinity-algebras-and-categories.md)
- [Liouville domains and symplectic completion](../exact-and-wrapped-fukaya-categories/liouville-domain-and-symplectic-completion.md)

## Proof depends on


- [Lagrangian intersection Floer homology](lagrangian-intersection-floer-homology.md)
- [$A_\infty$-algebras and $A_\infty$-categories](a-infinity-algebras-and-categories.md)
- [Stable disk moduli with boundary incidence constraints](cut-down-stable-disk-moduli.md)

## Expansion

The construction requires the following steps:

- Construct the Deligne–Mumford–Stasheff compactifications $\overline{\mathcal R}^{d+1}$ of boundary-marked disk domains and choose universal strip-like ends and perturbation data compatible with gluing (Seidel, §9g–9j).
- Prove transversality and Gromov compactness for perturbed polygons, handling constant and nonconstant solutions with inhomogeneous Hamiltonian perturbations and ruling out sphere and disk bubbling in the exact setting.
- Orient the determinant lines coherently using the Lagrangian spin data and verify the $A_\infty$ signs under gluing (Seidel, §11–12).
- Prove quasi-equivalence for different auxiliary perturbation choices and construct cohomological units.
- Construct the closed non-exact category over $\Lambda$ using Kuranishi perturbations, homotopy units, and bulk-deformed operations (Fukaya–Oh–Ohta–Ono 2009; Sheridan 2015). The [stable disk incidence space](cut-down-stable-disk-moduli.md) gives the geometric input for disk operations on a single Lagrangian. The construction still requires coherent oriented virtual chains for these disk spaces and for polygons with several Lagrangian boundary conditions, together with the homotopy units and bulk-deformed operations.

## Sources


- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, Zurich Lectures in Advanced Mathematics, European Mathematical Society, 2008, [doi:10.4171/063](https://doi.org/10.4171/063), Chapter 2, §9–12 (Construction of the exact Fukaya category $\mathcal F(M)$).
- K. Fukaya, Y.-G. Oh, H. Ohta, and K. Ono, *Lagrangian Intersection Floer Theory: Anomaly and Obstruction*, AMS/IP Studies in Advanced Mathematics 46, American Mathematical Society, 2009, [doi:10.1090/amsip/046.1](https://doi.org/10.1090/amsip/046.1), Chapters 3 and 7 (Filtered $A_\infty$-structures and Fukaya categories of compact Lagrangians).
- K. Fukaya, Y.-G. Oh, H. Ohta, and K. Ono, “Lagrangian Floer Theory on Compact Toric Manifolds I,” Duke Mathematical Journal 151 (2010), arXiv:0802.1703v3, §3, equation (3.3) and its incidence-space setup (arXiv p. 18).

