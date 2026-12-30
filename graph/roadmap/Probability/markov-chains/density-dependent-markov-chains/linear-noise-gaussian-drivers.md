# Gaussian drivers of the linear noise equation

Let $d\ge 1$ be an integer, $T>0$, and $\Lambda\subseteq\mathbb R^d$ a
finite set. For each $\ell\in\Lambda$ let $b_\ell\colon[0,T]\to[0,\infty)$
be continuous. Put

$$
\tau_\ell(t)=\int_0^t b_\ell(s)\,ds,\qquad
G(t)=\sum_{\ell\in\Lambda} b_\ell(t)\,\ell\ell^{\mathsf T},\qquad
H(t)=G(t)^{1/2},
$$

where the square root is symmetric and positive semidefinite.
On a probability space let $W$ be a standard $d$-dimensional Brownian motion
and $(B_\ell)_{\ell\in\Lambda}$ a family of independent standard real Brownian
motions. No independence between $W$ and this family is required.

The two processes

$$
Z_t=\int_0^t H(s)\,dW_s,\qquad
Y_t=\sum_{\ell\in\Lambda}\ell\,B_\ell(\tau_\ell(t)),\qquad 0\le t\le T,
$$

are centered Gaussian processes with the same law on
$C([0,T],\mathbb R^d)$ with its uniform topology. Here $Z$ uses the
continuous version of the coordinatewise Itô integral, with
$Z_t^i=\sum_{j=1}^d\int_0^t H_{ij}(s)\,dW^j_s$. It is adapted to
the natural filtration of $W$ augmented by null sets. For all
$s,t\in[0,T]$,

$$
\mathbb E[Z_s Z_t^{\mathsf T}]=\mathbb E[Y_s Y_t^{\mathsf T}]
=\int_0^{\min(s,t)}G(u)\,du.
$$

The matrices $G(t)$ may be singular and the clocks may be constant on
intervals. If $\Lambda$ is empty or all rates vanish identically, both
processes are almost surely zero.

## Depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Adapted processes](../../stochastic-processes/adapted-processes/measurability-at-the-current-time.md)
- [Itô integral process](../../stochastic-calculus/it-integral/ito-integral-2.md)
- [Joint Gaussian laws at finite sets of times](../../stochastic-processes/gaussian-processes/joint-gaussian-laws-at-finite-sets-of-times.md)
- [Existence of positive square roots](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md)
- [Uniqueness of positive square roots](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md)

## Proof depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md) for independence of coordinates and the Gaussian increment laws
- [Uniqueness of positive square roots](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md) for continuity at singular matrices
- [Continuous modification of the Itô integral](../../stochastic-calculus/it-integral/ito-integral-continuous-modification.md)
- [Itô integral of a single-step integrand](../../stochastic-calculus/it-integral/ito-integral-indicator-ioc.md)
- [Additivity of the Itô integral](../../stochastic-calculus/it-integral/ito-integral-add-of-is-pre-brownian-real.md)
- [Difference isometry](../../stochastic-calculus/it-integral/ito-integral-isometry-sub-of-is-pre-brow.md)
- [Wiener integrals of deterministic integrands are Gaussian](../../stochastic-calculus/it-integral/wiener-integrals-of-deterministic-integrands-are-gaussian.md)
- [Concatenation of independent Gaussian random vectors](../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/map-sum-equiv-prod-symm-of-indep-fun.md)
- [Linear images of multivariate Gaussians](../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/map-to-euclidean-lin-multivariate-gaussi.md)
- [Gaussian process laws are determined by mean and covariance](../../stochastic-calculus/ornstein-uhlenbeck-process/map-restrict-eq-of-covariance-eq.md)
- [Testing equality on finite time sets](../../stochastic-processes/finite-dimensional-marginals-determine-the-proce/testing-equality-on-finite-time-sets.md)
- [Evaluations generate the Borel σ-algebra of continuous maps](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/borel-sigma-algebra-of-continuous-maps.md)

## Expansion

The comparison needs continuity of the matrix square root even at a
change of rank, the joint law of the coordinate integrals at several
times, and the covariance of the Brownian motions on their separate clocks.

## Sources

- The form given here and its proof are derived here.
