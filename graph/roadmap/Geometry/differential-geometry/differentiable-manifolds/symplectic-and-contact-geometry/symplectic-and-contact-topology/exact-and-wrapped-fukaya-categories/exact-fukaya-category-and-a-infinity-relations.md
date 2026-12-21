# The exact Fukaya $A_\infty$-category and Stasheff relations

For a Liouville manifold with $2c_1 = 0$, compact exact graded Spin Lagrangian branes equipped with consistent regular perturbation data form a cohomologically unital $\mathbb Z$-graded $A_\infty$-category $\mathcal F(\widehat W)$ independent of auxiliary choices up to $A_\infty$ quasi-equivalence.

Let $(\widehat W, \widehat\lambda)$ be a $2n$-dimensional Liouville manifold with $2c_1(\widehat W) = 0$ and fix a coefficient field $\mathbb K$ (or $\mathbb Z$). Let $\mathcal F(\widehat W)$ have objects the compact exact graded Spin Lagrangian branes in $\widehat W$, morphism complexes $CF^*(L_0, L_1)$, and operations $\{\mu^d\}_{d \ge 1}$ defined by counting rigid perturbed pseudoholomorphic $(d+1)$-gons with respect to a regular universal consistent choice of Floer and perturbation data.

1. **Stasheff $A_\infty$-relations:** For every $d \ge 1$ and composable generators $x_j \in CF^*(L_{j-1}, L_j)$, the operations $\{\mu^d\}_{d \ge 1}$ satisfy the Stasheff quadratic identities

$$
\sum_{m=1}^{d} \sum_{n=0}^{d-m} (-1)^{\maltese_n} \mu^{d-m+1}\bigl(x_d, \dots, x_{n+m+1}, \mu^m(x_{n+m}, \dots, x_{n+1}), x_n, \dots, x_1\bigr) = 0.
$$

2. **Cohomological unitality:** Counting rigid perturbed once-punctured disks with boundary on $L$ defines a cocycle $e_L \in CF^0(L, L)$ whose cohomology class $[e_L] \in HF^0(L, L)$ is a two-sided identity for $\mu^2$, making $\mathcal F(\widehat W)$ a cohomologically unital $A_\infty$-category.

3. **Invariance:** Any two regular universal consistent choices of Floer and perturbation data produce $A_\infty$-quasi-equivalent Fukaya categories, and exact symplectomorphisms (in particular Hamiltonian isotopies) act on $D^\pi \mathcal F(\widehat W)$ by exact triangulated autoequivalences.

## Depends on


- [$A_\infty$-categories and the cohomological category](../a-infinity-structures-and-homological-perturbation/a-infinity-category-and-cohomological-category.md)
- [$A_\infty$-functors and quasi-equivalences](../a-infinity-structures-and-homological-perturbation/a-infinity-functors-and-quasi-equivalences.md)
- [Perturbed pseudoholomorphic polygons and $A_\infty$ composition maps $\mu^d$](perturbed-pseudoholomorphic-polygons-and-a-infinity-maps.md)
- [Liouville domains and symplectic completion](liouville-domain-and-symplectic-completion.md)
- [Exact, graded, and Spin Lagrangian branes](exact-graded-and-spin-lagrangian-branes.md)
- [Twisted complexes and the split-closed derived category of an $A_\infty$-category](../floer-theory-and-fukaya-categories/twisted-complexes-and-split-closed-derived-category.md)

## Proof depends on


- [$A_\infty$-categories and the cohomological category](../a-infinity-structures-and-homological-perturbation/a-infinity-category-and-cohomological-category.md)
- [$A_\infty$-functors and quasi-equivalences](../a-infinity-structures-and-homological-perturbation/a-infinity-functors-and-quasi-equivalences.md)
- [Perturbed pseudoholomorphic polygons and $A_\infty$ composition maps $\mu^d$](perturbed-pseudoholomorphic-polygons-and-a-infinity-maps.md)
- [Ends of one-dimensional Floer polygon moduli](ends-of-one-dimensional-polygon-moduli.md)

## Expansion

- **Generic transversality:** Use Sard–Smale on Banach manifolds of $W^{1,p}$ maps to prove that generic universal consistent perturbation data are regular and give smooth polygon moduli of the expected dimensions for every $d\ge1$.
- **Compactness and collar gluing:** Prove Gromov compactness for the one-dimensional moduli, including exclusion of sphere and disk bubbles by exactness. Establish the compact one-manifold structure and the gluing collars at strip breaks and at the two-level polygon configurations indexed by associahedron facets. The classification of polygon ends for $d\ge2$ assumes the compactification and expected codimension properties; the analytic compactification and gluing for $d=1$ also require proof.
- **Coherent orientations and signs:** Construct coherent determinant-line orientations from the Spin structures and compute their gluing signs, including the Koszul factor $(-1)^{\maltese_n}$ in the Stasheff identity.
- **Categorical continuation and units:** Construct the two-copy enlargement $\mathcal F^{\mathrm{tot}}$ and prove that the inclusions for the two choices of data give an $A_\infty$ quasi-equivalence. Prove that the once-punctured-disk count defines a degree-zero cocycle and that its class acts as a two-sided identity. Establish the induced action of exact symplectomorphisms, including Hamiltonian isotopies, on the split-closed derived category by exact triangulated autoequivalences.

## Sources

- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, §9i–10b and §12g (Construction and invariance of $\mathcal F(M)$), [doi:10.4171/063](https://doi.org/10.4171/063).
- D. Auroux, *A beginner's introduction to Fukaya categories*, Bolyai Soc. Math. Stud. 26, Springer, 2014, 85–136, Proposition 2.4 and §2.3, [doi:10.1007/978-3-319-02036-5_3](https://doi.org/10.1007/978-3-319-02036-5_3).
