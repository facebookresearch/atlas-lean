# A surface that locally supports another is tangent to it

If one smooth surface stays on one side of another near a common point, the two surfaces have the same tangent plane
there.

**Lemma.** Let $\Sigma_1, \Sigma_2 \subseteq \mathbb{R}^3$ be smooth surfaces with a common point $p$. Suppose that
$\Sigma_2$ does not cross $\Sigma_1$ near $p$, in the following sense: there are an open neighbourhood $U$ of $p$ and a
smooth function $f \colon U \to \mathbb{R}$ with nowhere-vanishing gradient such that $\Sigma_1 \cap U = f^{-1}(0)$ and
$f(x) \ge 0$ for every $x \in \Sigma_2 \cap U$. Then $\Sigma_1$ and $\Sigma_2$ have the same
[tangent plane](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/tangent-plane-of-an-embedded-surface.md) at $p$.

## Depends on

- [Tangent plane of a smooth embedded surface](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/tangent-plane-of-an-embedded-surface.md)
- [Tangent vectors of a surface](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/tangent-vectors.md)

## Proof depends on

- [Fréchet derivative of a composition](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md), for the derivative of $f$ along curves in the surfaces
- [Fermat's theorem in normed spaces](../../../Analysis/calculus-in-normed-spaces/fermat-rule/is-local-extr-has-fderiv-at-eq-zero.md), for curves in $\Sigma_2$ through $p$, along which $f$ is smallest at $p$, and for curves in $\Sigma_1$, along which $f$ is constant, so that both tangent planes lie in the kernel of the derivative of $f$ at $p$
- [Rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md), so that this kernel is two-dimensional
- [Strict dimension bound for nested subspaces](../../../Algebra/zeros-of-polynomials/trinomial-root-counts-over-finite-fields/strict-dimension-bound-for-subspaces.md), so that each tangent plane equals that kernel

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), §12A, Exercise 12.1, p. 104, and its semisolution, p. 196. The sides of $\Sigma_1$ near $p$ are described, as in that semisolution, by the sign of a local defining function.
