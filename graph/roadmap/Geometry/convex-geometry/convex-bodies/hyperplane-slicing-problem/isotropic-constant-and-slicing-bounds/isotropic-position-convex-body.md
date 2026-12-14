# Isotropic position of a convex body

A convex body $K \subset \mathbb{R}^n$ is in isotropic position if it has volume $1$, barycenter at the origin, and scalar covariance matrix $L^2 I_n$.

Let $n \ge 0$ and let $K \subset \mathbb{R}^n$ be a [convex body](../is-convex-body.md): a compact convex set with nonempty interior.

$K$ is said to be in isotropic position if:

1. $\mathrm{vol}_n(K) = 1$;
2. its barycenter lies at the origin: $\int_K x_i\,dx = 0$ for every coordinate $i$;
3. its covariance matrix is a scalar multiple of the identity: there is a real number $L$ with

$$\int_K x_i x_j\,dx = L^2\,\delta_{ij} \qquad \text{for all } i, j.$$

## Related topics

- [Isotropic constant of a convex body](../../../../../Probability/high-dimensional-probability/isotropic-constant-of-log-concave-laws/body-isotropic-constant.md) defines the affine-invariant isotropic constant $L_K$.
- [Supremum of isotropic constants in a fixed dimension](../../../../../Probability/high-dimensional-probability/isotropic-constant-of-log-concave-laws/dimension-body-supremum.md) defines its supremum $L_n$ over the convex bodies of $\mathbb{R}^n$.

## Sources

- V. D. Milman and A. Pajor, *Isotropic position and inertia ellipsoids and zonoids of the unit ball of a normed $n$-dimensional space*, in *Geometric Aspects of Functional Analysis*, Lecture Notes in Mathematics 1376, Springer (1989), 64–104, [DOI: 10.1007/bfb0090049](https://doi.org/10.1007/bfb0090049).
- S. Brazitikos, A. Giannopoulos, P. Valettas, and B.-H. Vritsiou, *Geometry of Isotropic Convex Bodies*, AMS Mathematical Surveys and Monographs 196 (2014), Ch. 2, [DOI: 10.1090/surv/196](https://doi.org/10.1090/surv/196).
