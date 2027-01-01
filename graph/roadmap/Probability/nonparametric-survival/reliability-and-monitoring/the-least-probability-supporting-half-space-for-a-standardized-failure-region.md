# The least-probability supporting half-space for a standardized failure region

Let $n\ge 1$ be an integer and let $Z$ have the standard Gaussian law on Euclidean $\mathbb R^n$.
Fix $\mu\in\mathbb R^n$ and a diagonal matrix $D$ with strictly positive diagonal entries.
The basic variables are $X=\mu+DZ$, with standardization $z=D^{-1}(x-\mu)$.
For a Borel measurable function $g:\mathbb R^n\to\mathbb R$, failure means $g(X)\le 0$.
Suppose the standardized failure region

$$
K=\{z\in\mathbb R^n:g(\mu+Dz)\le 0\}
$$

is nonempty, closed and convex, with $0\notin K$. Write $\Phi$ for the standard normal distribution
function.

There is a unique point $z_*$ of minimum Euclidean norm in $K$, the **design point** $P_K(0)$.
The reliability index $\beta=\|z_*\|$ is positive. The closed half-space

$$
H=\{z\in\mathbb R^n:\langle z_*,z\rangle\ge\beta^2\}
$$

contains $K$ and has $z_*$ on its boundary. Among all proper closed half-spaces containing $K$,
$H$ uniquely minimizes standard Gaussian probability. More precisely, for every unit vector
$u\in\mathbb R^n$ and $t\in\mathbb R$ such that $K\subseteq H_{u,t}=\{z:\langle u,z\rangle\ge t\}$,

$$
\Pr(Z\in H_{u,t})\ge\Pr(Z\in H)=\Phi(-\beta)>0,
$$

with equality in the first inequality if and only if $u=z_*/\beta$ and $t=\beta$.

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
- [Half-spaces](../../high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/kannan-lov-sz-simonovits-conjecture/is-halfspace.md)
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
- [Affine half-space probability under the standard Gaussian](../structural-and-system-reliability/gaussian-affine-failure/std-gaussian-affine-le-measure.md)
- [Strict increase of the Gaussian CDF](../../distributions/continuous/gaussian-and-log-normal-laws/continuity-of-the-gaussian-cdf/strict-mono-cdf-gaussian-real.md)

## Expansion

Separate the supporting inequality at the nearest point from the comparison with all containing
half-spaces. Include the equality condition for the unit normal and threshold even when $K$ has
empty interior.

## Sources

- The supporting half-space and its unique minimum probability are derived here. The linked
  definitions fix the Euclidean norm, Gaussian law and distribution function conventions.
