# Isotropic position of a convex body

A convex body $K \subset \mathbb{R}^n$ is in isotropic position if it has volume $1$, barycenter at the origin, and scalar covariance matrix $L_K^2 I_n$, where $L_K$ is its isotropic constant.

Let $n \ge 1$ and let $K \subset \mathbb{R}^n$ be a convex body (a compact convex set with nonempty interior, hence $\mathrm{vol}_n(K) > 0$).

$K$ is said to be in isotropic position if:

1. $\mathrm{vol}_n(K) = 1$;
2. its barycenter lies at the origin, $\int_K x\,dx = 0$;
3. its covariance matrix is a scalar multiple of the identity, so that for every unit vector $\theta \in \mathbb{S}^{n-1}$,

$$\int_K \langle x, \theta \rangle^2\,dx = L_K^2,$$

where $L_K > 0$ is the isotropic constant of $K$.

Every convex body admits an affine image $T(K)$ in isotropic position, unique up to orthogonal transformations; the isotropic constant $L_K$ and its dimension-$n$ supremum $L_n$ are invariant under invertible affine maps.

## Depends on

- [Convex bodies in $\mathbb{R}^n$](../is-convex-body.md)
- [Isotropic constant of a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-isotropic-constant.md)

## Proof depends on

None.

## Remarks

The affine-invariant isotropic constant $L_K$ and its $n$-dimensional supremum $L_n$ are defined at [Isotropic constant of a convex body](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/body-isotropic-constant.md) and [Supremum of isotropic constants in a fixed dimension](../../../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/dimension-body-supremum.md).

## Sources

- V. D. Milman and A. Pajor, *Isotropic position and inertia ellipsoids and zonoids of the unit ball of a normed $n$-dimensional space*, in *Geometric Aspects of Functional Analysis*, Lecture Notes in Mathematics 1376, Springer (1989), 64–104, [DOI: 10.1007/bfb0090049](https://doi.org/10.1007/bfb0090049).
- S. Brazitikos, A. Giannopoulos, P. Valettas, and B.-H. Vritsiou, *Geometry of Isotropic Convex Bodies*, AMS Mathematical Surveys and Monographs 196 (2014), Ch. 2, [DOI: 10.1090/surv/196](https://doi.org/10.1090/surv/196).
