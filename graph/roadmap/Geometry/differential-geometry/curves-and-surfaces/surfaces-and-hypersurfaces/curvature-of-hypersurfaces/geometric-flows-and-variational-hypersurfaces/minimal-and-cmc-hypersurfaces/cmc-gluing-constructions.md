# Alexandrov rigidity and Kapouleas constant-mean-curvature gluing constructions

While every compact embedded constant-mean-curvature (CMC) hypersurface in $\mathbb{R}^{n+1}$ is a round sphere (Alexandrov) and every immersed CMC $2$-sphere in $\mathbb{R}^3$ is round (Hopf), Kapouleas's singular-perturbation gluing constructions produce abundant complete embedded and compact higher-genus immersed CMC surfaces in $\mathbb{R}^3$.

1. (**Alexandrov and Hopf sphere rigidity.**)
   - (**Alexandrov's soap-bubble theorem, 1958.**) Every compact, connected, smoothly embedded hypersurface $\Sigma^n \subset \mathbb{R}^{n+1}$ ($n \ge 1$) of constant scalar mean curvature $H \equiv c \ne 0$ is a round $n$-sphere of radius $n/|c|$.
   - (**Hopf's theorem, 1951.**) Every smoothly immersed CMC $2$-sphere in $\mathbb{R}^3$ is a round $2$-sphere (whereas Wente 1986 constructed immersed CMC tori of genus $1$ in $\mathbb{R}^3$).

2. (**Kapouleas CMC gluing constructions.**) Dropping compactness (for embedded surfaces) or embeddedness (for compact surfaces of higher genus) yields rich families of CMC surfaces in $\mathbb{R}^3$ with constant scalar mean curvature $H \equiv 2$ (normalized to unit spheres of radius $1$ under the sum convention $H = \kappa_1 + \kappa_2$):
   - (**Complete embedded CMC surfaces, Kapouleas 1990.**) Given a finite balanced graph $\Gamma \subset \mathbb{R}^3$ with $k \ge 3$ rays whose finite edges have lengths near even integers (fitting tangent chains of unit spheres) and whose balancing forces satisfy Kapouleas's flexibility and non-degeneracy conditions at every vertex, gluing unit spheres at the vertices to thin Delaunay unduloid necks of small neck parameter $\tau > 0$ via Lyapunov–Schmidt reduction yields a smooth, complete, properly embedded CMC surface in $\mathbb{R}^3$ of prescribed finite genus $g \ge 0$ and $k \ge 3$ Delaunay ends.
   - (**Compact higher-genus immersed CMC surfaces, Kapouleas 1991, 1995.**) Gluing flexible balanced configurations of unit spheres and thin Delaunay necks produces smooth, compact, connected, immersed CMC surfaces in $\mathbb{R}^3$ of every genus $g \ge 3$ (Kapouleas 1991), and fusing Wente tori produces compact immersed CMC surfaces of genus $g = 2$ as well (Kapouleas 1995), realizing every genus $g \ge 2$.

## Depends on

- [First and second variation of hypersurface area and the Jacobi operator](../mean-curvature-flow/first-and-second-variation-of-hypersurface-area.md)
- [Mean curvature of the unit sphere](../../curvature-of-regular-level-sets/level-set-mean-curvature-sphere.md)

## Proof depends on

- [First and second variation of hypersurface area and the Jacobi operator](../mean-curvature-flow/first-and-second-variation-of-hypersurface-area.md)
- [Mean curvature of the unit sphere](../../curvature-of-regular-level-sets/level-set-mean-curvature-sphere.md)

## Expansion

A complete expansion should decompose the rigidity and gluing pipeline into:

1. Alexandrov's method of moving planes using the elliptic Hopf boundary-point lemma to prove reflection symmetry across hyperplanes in every direction, and Hopf's holomorphic quadratic differential on CMC $2$-spheres.
2. Explicit parametrization of the one-parameter family of rotationally symmetric Delaunay unduloids ($H \equiv 2$) with neck parameter $\tau \in (0, 1/4)$ and construction of initial approximate CMC surfaces by smoothly transitioning between tangent unit spheres and rescaled Delaunay necks (and fusing Wente tori for genus $2$).
3. Weighted Hölder-space linear theory for the Jacobi operator $L = \Delta + |A|^2$ on unit spheres (whose kernel consists of the $3$-dimensional space of coordinate translations) and thin Delaunay necks.
4. Matching of geometric parameters (sphere displacements, neck sizes, and non-degenerate force-balancing conditions) to cancel the approximate cokernel of $L$, followed by contraction mapping and Lyapunov–Schmidt reduction for sufficiently small $\tau > 0$.

## Sources

- A. D. Alexandrov, [*Uniqueness theorems for surfaces in the large. I–V*](https://doi.org/10.1090/trans2/021/09), Amer. Math. Soc. Transl. (2) 21 (1962), 341–416 (Part V, pp. 412–416; Russian original, Vestnik Leningrad. Univ. 13 (1958), no. 19, 5–8).
- H. Hopf, [*Über Flächen mit einer Relation zwischen den Hauptkrümmungen*](https://doi.org/10.1002/mana.3210040122), Math. Nachr. 4 (1950/1951), 232–249.
- H. C. Wente, [*Counterexample to a conjecture of H. Hopf*](https://doi.org/10.2140/pjm.1986.121.193), Pacific J. Math. 121 (1986), 193–243, Theorem 1.1.
- N. Kapouleas, [*Complete constant mean curvature surfaces in Euclidean three-space*](https://doi.org/10.2307/1971494), Ann. of Math. (2) 131 (1990), 239–330, Theorem 1.1.
- N. Kapouleas, [*Compact constant mean curvature surfaces in Euclidean three-space*](https://doi.org/10.4310/jdg/1214446560), J. Differential Geom. 33 (1991), 683–715, Theorem 1.1.
- N. Kapouleas, [*Constant mean curvature surfaces constructed by fusing Wente tori*](https://doi.org/10.1007/BF01245190), Invent. Math. 119 (1995), 443–518, Theorem 1.1.
