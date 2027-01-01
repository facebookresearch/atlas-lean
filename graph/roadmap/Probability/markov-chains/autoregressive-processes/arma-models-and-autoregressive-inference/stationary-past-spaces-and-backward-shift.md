# Past spaces and the backward shift of a weakly stationary process

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$ and $(\Omega,\mathcal F,\mathbb P)$ a probability space.
In $L^2(\mathbb P;\mathbb K)$, random variables with finite second moment are identified up to almost sure equality.
Use the inner product $\langle Y,W\rangle=\mathbb E[\overline Y W]$, linear in the second argument.

Let $(X_t)_{t\in\mathbb Z}$ be centered and weakly stationary: each $X_t$ belongs to this space,
$\mathbb E X_t=0$ and $\langle X_s,X_t\rangle$ depends only on $t-s$ for all integers $s,t$.
Define the process space, the past through time $t$ and the remote past by

$$
H=\overline{\operatorname{span}}_{\mathbb K}\{X_s:s\in\mathbb Z\},\qquad
M_t=\overline{\operatorname{span}}_{\mathbb K}\{X_s:s\le t\},\qquad
M_{-\infty}=\bigcap_{s\in\mathbb Z} M_s,
$$

with closures in the $L^2$ norm. These are closed Hilbert subspaces of $L^2$ consisting of centered variables,
with $M_s\subseteq M_t$ for $s\le t$.

There is a unique surjective linear isometry $B:H\to H$ with $B X_s=X_{s-1}$ for all $s$.
It maps $M_t$ onto $M_{t-1}$ and $M_{-\infty}$ onto itself.
For each $t$, the isometry $B_t:M_t\to M_t$ obtained by restriction has residual subspace

$$
\bigcap_{n\ge 0}\operatorname{ran}(B_t^n)=M_{-\infty}.
$$

## Depends on

- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) for real or complex expectations
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [A norm-preserving semilinear map](../../../../Analysis/banach-spaces/normed-spaces/linear-isometries-of-normed-spaces/a-norm-preserving-semilinear-map.md)
- [Closed linear subspace](../../../../Topology/topological-modules/closed-linear-subspace.md)
- [Residual subspace of an isometry](../../../../Analysis/operator-theory/bounded-operators/wold-decomposition/residual-sub.md)

## Proof depends on

- [Hölder's inequality](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Completeness of $L^p$ for $1\le p\le\infty$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [The image of the linear combination map](../../../../LinearAlgebra/bases-and-dimension/linear-combinations-and-spans/the-image-of-the-linear-combination-map.md)
- [Cauchy–Schwarz inequality](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Integrating the pointwise inner product](../../../../MeasureTheory/lp-spaces/the-inner-product-of-square-integrable-functions/integrating-the-pointwise-inner-product.md): expectation is pairing with $1$ in the first argument.
- [Constant functions are integrable on a finite measure space](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md): the constant $1$ and its squared modulus are integrable.
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md): the constant $1$ has squared $L^2$ norm one.
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md): linear combinations of approximating vectors approximate the corresponding linear combination.
- [A point lies in the closure of a subset of a topological space iff every open set containing the point meets the subset](../../../../Topology/topological-spaces/closure-neighbourhood-characterization.md): apply the expectation bound to approximations from the span.
- [The closure of a subset of a topological space is closed](../../../../Topology/topological-spaces/closure-is-closed.md)
- [An arbitrary intersection of closed sets is closed](../../../../Topology/topological-spaces/open-and-closed-sets/closed-intersection-of-an-indexed-family.md): the remote past is closed.
- Mathlib `IsClosed.completeSpace_coe`: a closed subset of a complete uniform space is complete with the induced uniformity.
- [Isometry between closed spans from equal Gram matrices](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/isometry-between-closed-spans-from-equal-gram-matrices.md): take $x_s=X_s$ and $y_s=X_{s-1}$; the time differences are unchanged.
- [Isometries of extended pseudometric spaces are continuous](../../../../Topology/metric-spaces/isometries-of-extended-pseudometric-spaces/continuity-of-isometries.md): both $B$ and its inverse are continuous.
- [A continuous map sends the closure of a set into the closure of its image](../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-image-of-closure.md): apply this to $B$ and $B^{-1}$ on the two algebraic past spans to obtain $B(M_t)=M_{t-1}$.

## Expansion

Formalize the shift of each past space and identify the range of the
$n$th power of the restriction with $M_{t-n}$ inside $M_t$.

## Sources

- The result is derived here.
