# Bishop–Gromov monotonicity and Perelman stability for Alexandrov spaces

Every finite-dimensional $\mathrm{CBB}(\kappa)$ Alexandrov space has integer Hausdorff dimension $n$, satisfies Bishop–Gromov volume ratio monotonicity for $n$-dimensional Hausdorff measure, and obeys Perelman's stability theorem: non-collapsing Gromov–Hausdorff sequences of compact $n$-dimensional $\mathrm{CBB}(\kappa)$ spaces are eventually homeomorphic to their limit.

Let $(X, d)$ be a $\mathrm{CBB}(\kappa)$ Alexandrov space of finite Hausdorff dimension.

1. (**Integer dimension and Bishop–Gromov monotonicity.**) The Hausdorff dimension of $X$ is a nonnegative integer $n = \dim_H(X) \in \mathbb{N}$, equal to the topological covering dimension. Let $\mathcal{H}^n$ denote $n$-dimensional Hausdorff measure normalized to agree with Lebesgue measure on $\mathbb{R}^n$, and let $V_\kappa^n(r)$ denote the volume of a radius-$r$ ball in the $n$-dimensional space form $M_\kappa^n$ of constant curvature $\kappa$. Then for every $p \in X$, the ratio $r \mapsto \mathcal{H}^n(B(p, r)) / V_\kappa^n(r)$ is nonincreasing on $(0, \infty)$ (on $(0, \pi/\sqrt{\kappa}]$ when $\kappa > 0$) and bounded above by $1$.
2. (**Perelman's stability theorem.**) Let $(X_j)$ be a sequence of compact $n$-dimensional $\mathrm{CBB}(\kappa)$ Alexandrov spaces converging in the Gromov–Hausdorff distance to a compact $\mathrm{CBB}(\kappa)$ Alexandrov space $X$ of the **same** dimension $n$ (non-collapsing). Then for all sufficiently large $j$, $X_j$ is homeomorphic to $X$.

## Depends on

- [Alexandrov space of curvature bounded below](alexandrov-space-curvature-bounded-below.md)
- [Space of directions as a metric completion](completed-space-of-directions.md)
- [Metric tangent cone at a point](metric-tangent-cone.md)
- [Gromov's pointed precompactness theorem](../../pointed-gromov-hausdorff-convergence/gromov-hausdorff-theory/gromov-pointed-precompactness-theorem.md)

## Proof depends on


- [Toponogov–Burago–Gromov–Perelman globalization theorem](toponogov-globalization-for-alexandrov-spaces.md)
- [Comparison strainers at a point](comparison-strainers.md)
- [Local strainer index and Hausdorff dimension](local-strainer-dimension.md)
- [Compactness and diameter of the space of directions](compactness-of-directions.md)
- [Pointed blow-up to the metric tangent cone](tangent-cone-as-pointed-limit.md)
- [Nonnegative curvature of the tangent cone](nonnegative-curvature-of-the-tangent-cone.md)
- [Curvature of the space of directions](curvature-of-the-space-of-directions.md)
- [Dimensions of the space of directions and tangent cone](dimensions-of-directions-and-tangent-cone.md)
- [Admissible scalar functions on Alexandrov spaces](admissible-distance-function.md)
- [Differential pairing for admissible scalar functions](admissible-differential-pairing.md)
- [Upper semicontinuity of the admissible differential pairing](admissible-angle-pairing-upper-limit.md)
- [Regular points of admissible maps](regular-admissible-distance-map.md)

## Expansion

1. Develop $(n,\delta)$-strainers and their distance-coordinate maps, prove the bi-Lipschitz chart statement on the open dense regular set, and establish that Hausdorff and topological covering dimension coincide and are integer-valued.
2. Establish the contraction estimate for radial geodesic projection toward the center and use it to prove Bishop–Gromov monotonicity and the upper bound of $1$ for the normalized Hausdorff volume ratio, with the stated radius range for positive curvature.
3. Starting from admissible coordinate factorizations, the regularity definition, and the upper semicontinuity of the differential pairing, establish the distance-function regularity criteria, including regularity on sufficiently small punctured balls, and prove persistence of regularity under lifting. Prove the local fibration theorem for regular maps, construct the local stability homeomorphisms near points of each rank, and prove the product-compatible gluing step that assembles them into a global homeomorphism.

## Sources

- Yu. Burago, M. Gromov, and G. Perelman, [*A. D. Alexandrov spaces with curvature bounded below*](https://doi.org/10.1070/RM1992v047n02ABEH000877), Russian Math. Surveys 47:2 (1992), 1–58, §10.
- D. Burago, Yu. Burago, and S. Ivanov, [*A Course in Metric Geometry*](https://doi.org/10.1090/gsm/033), AMS GSM 33, 2001, Ch. 10, §§10.6–10.8.
- V. Kapovitch, [*Perelman's stability theorem*](https://doi.org/10.4310/SDG.2006.v11.n1.a5), Surveys in Differential Geometry XI (2007), 103–136.
