# Design-point bound for a convex Gaussian failure set

Let $n\ge 1$ be an integer and let $Z$ have the standard Gaussian law on Euclidean $\mathbb R^n$. Fix $\mu\in\mathbb R^n$ and a diagonal matrix $D$ with strictly positive diagonal entries. The basic variables are $X=\mu+DZ$, with standardization $z=D^{-1}(x-\mu)$. Let $g:\mathbb R^n\to\mathbb R$ be Borel measurable, with failure defined by $g(X)\le 0$. Assume the standardized failure set

$$
K=\{z\in\mathbb R^n:g(\mu+Dz)\le 0\}
$$

is nonempty, closed and convex, and $0\notin K$.

There is a unique **design point** $z_*$ of minimum Euclidean norm in $K$. Write $\beta=\|z_*\|$ for the reliability index in this model and $\Phi$ for the standard normal distribution function. Then $\beta>0$, and the half-space

$$
H=\{z\in\mathbb R^n:\langle z_*,z\rangle\ge\beta^2\}
$$

contains $K$ with $z_*$ on its boundary. The failure probability satisfies

$$
\Pr(g(X)\le 0)\le\Pr(Z\in H)=\Phi(-\beta).
$$

The bound is sharp: if $g(\mu+Dz)=a-\langle b,z\rangle$ for all $z$, with $a>0$ and $0\ne b\in\mathbb R^n$, then $z_*=ab/\|b\|^2$, $\beta=a/\|b\|$ and $K=H$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Positive-definite real or complex inner product](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Putting a family on the diagonal](../../../LinearAlgebra/special-matrices/diagonal-matrices/putting-a-family-on-the-diagonal.md)
- [Inverse of a square matrix](../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Multivariate normal distribution](../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [Standard normal CDF](../../central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Nearest-point projection onto a convex set](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md)

## Proof depends on

- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)
- [Finite-dimensional subspaces are complete](../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [Existence and uniqueness of the nearest point](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/exists-unique-nearest-point-of-complete.md)
- [Nearest-point criterion on a convex set](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/nearest-point-criterion-on-a-convex-set.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Continuous semilinear maps](../../../Topology/topological-modules/continuous-linear-maps/continuous-semilinear-maps.md)
- [The operator norm as the infimum of uniform bounds](../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-of-a-bounded-linear-map/the-operator-norm-as-the-infimum-of-uniform-boun.md)
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Monotonicity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)
- [Affine half-space probability under the standard Gaussian](../structural-and-system-reliability/gaussian-affine-failure/std-gaussian-affine-le-measure.md)

## Expansion

- The supporting half-space at the design point.
- Sharpness for affine limit states.

## Sources

- The design-point bound and its affine equality case are derived here. The linked definitions fix the Euclidean norm, Gaussian law and distribution function conventions.
