# Reliability from the design-point norm and its sharp affine case

Let $n\ge 1$ be an integer, let $Z$ be standard Gaussian on Euclidean $\mathbb R^n$ and let
$X=\mu+DZ$ for $\mu\in\mathbb R^n$ and a diagonal matrix $D$ with strictly positive diagonal
entries. For a Borel measurable function $g:\mathbb R^n\to\mathbb R$, suppose that

$$
K=\{z\in\mathbb R^n:g(\mu+Dz)\le 0\}
$$

is nonempty, closed and convex, and $0\notin K$. Let $z_*=P_K(0)$ be the point of $K$ nearest
to zero, $\beta=\|z_*\|$ the reliability index and $H=\{z:\langle z_*,z\rangle\ge\beta^2\}$
the supporting half-space at the design point. With $\Phi$ the standard normal distribution
function, the failure probability satisfies

$$
\Pr(g(X)\le 0)\le\Pr(Z\in H)=\Phi(-\beta).
$$

The bound is sharp. If $g(\mu+Dz)=a-\langle b,z\rangle$ for every $z\in\mathbb R^n$, where
$a>0$ and $0\ne b\in\mathbb R^n$, then

$$
z_*=\frac{ab}{\|b\|^2},\qquad \beta=\frac{a}{\|b\|},\qquad K=H,
$$

and the failure probability equals $\Phi(-a/\|b\|)$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Positive-definite real or complex inner product](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Putting a family on the diagonal](../../../LinearAlgebra/special-matrices/diagonal-matrices/putting-a-family-on-the-diagonal.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Multivariate normal distribution](../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [Standard normal CDF](../../central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Half-spaces](../../high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/kannan-lov-sz-simonovits-conjecture/is-halfspace.md)
- [Nearest-point projection onto a convex set](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md)

## Proof depends on

- [The least-probability supporting half-space for a standardized failure region](the-least-probability-supporting-half-space-for-a-standardized-failure-region.md)
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Monotonicity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

Distinguish the probability bound for a convex region from the identity of sets in the affine
case. Express the affine normal in standardized coordinates.

## Sources

- The design-point bound and its affine equality case are derived here. The linked definitions
  fix the Euclidean norm, Gaussian law and distribution function conventions.
