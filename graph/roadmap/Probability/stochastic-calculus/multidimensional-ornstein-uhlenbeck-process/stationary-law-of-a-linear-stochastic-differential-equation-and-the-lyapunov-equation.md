# Stationary law of a linear stochastic differential equation and the Lyapunov equation

This node covers the stationary covariance of a multidimensional Ornstein-Uhlenbeck process. Let $A$ be a real $n \times n$ matrix whose
eigenvalues have negative real parts, $B$ a real $n \times k$ matrix and $W$ a $k$-dimensional Brownian motion, and let $X$ solve
$dX_t = AX_t\,dt + B\,dW_t$ with $X_0$ independent of $W$. Then the Lyapunov equation

$$A\Sigma + \Sigma A^{\mathsf T} + BB^{\mathsf T} = 0$$

has exactly one solution, $\Sigma = \int_0^\infty e^{As}BB^{\mathsf T}e^{A^{\mathsf T}s}\,ds$, which is symmetric positive semidefinite; the Gaussian
law $N(0, \Sigma)$ is the unique stationary law of $X$; and for every initial law with finite second moment the law of $X_t$ converges weakly
to $N(0, \Sigma)$ as $t \to \infty$.

## Depends on

- [Hurwitz matrix](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/is-hurwitz.md)
- [Exponential of a complex square matrix](../../../Analysis/complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)
- [Multidimensional Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Solution of a linear stochastic differential equation](solution-of-a-linear-stochastic-differential-equation.md)
- [Stationary probability measure of a linear stochastic differential equation](stationary-probability-measure-of-a-linear-stochastic-differential-equation.md)
- [Multivariate normal distribution](../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)

## Proof depends on

- [Gaussian law of the solution of a linear stochastic differential equation](gaussian-law-of-the-solution-of-a-linear-stochastic-differential-equation.md)
- [Integral solution of the Sylvester equation for Hurwitz matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/sylvester-and-lyapunov-matrix-equations/integral-solution-of-the-sylvester-equation-for-hurwitz-matrices.md)
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Continuous linear maps commute with interval integrals](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md)
- [Variation-of-constants formula for a linear stochastic differential equation](variation-of-constants-formula-for-a-linear-stochastic-differential-equation.md)
- [Itô integral process](../it-integral/ito-integral-2.md)
- [Exponential stability of linear differential equations](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/stability-of-linear-systems/asymptotic-stability-linear-differential-equations.md)
- [Characteristic function of a sum of independent random vectors](../../characteristic-functions/independence-and-characteristic-functions/char-fun-map-add-eq-mul.md)
- [Characteristic function of a linear image](../../../ComputerScience/machine-learning/unsupervised-learning/probabilistic-principal-component-analysis/char-fun-map-to-euclidean-lin.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Lévy's continuity theorem](../../characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md)
- [Eq multivariate Gaussian of char Fun eq](../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/eq-multivariate-gaussian-of-char-fun-eq.md)

## Background

- [Existence of the stationary Ornstein–Uhlenbeck process](../ornstein-uhlenbeck-process/exists-is-stationary-ornstein-uhlenbeck.md): the one-dimensional stationary process, given by its covariance.

## Expansion

The pages under `## Proof depends on` state some of its steps; a full expansion still needs the following.

- The equivalence of $D = e^{At}De^{A^{\mathsf T}t} + \Sigma(t)$ for all $t \ge 0$, where
  $\Sigma(t) = \int_0^t e^{As}BB^{\mathsf T}e^{A^{\mathsf T}s}\,ds$, and $AD + DA^{\mathsf T} = -BB^{\mathsf T}$; with
  [Gaussian law of the solution of a linear stochastic differential equation](gaussian-law-of-the-solution-of-a-linear-stochastic-differential-equation.md),
  it gives the stationarity of $N(0, D)$ for a symmetric positive semidefinite solution $D$ of the Lyapunov equation. Leads:
  Zakai and Snyders, equations (11)–(13), p. 30, and the proof of Theorem 4.1, (d) implies (a), p. 32 (not read; unverified);
  Särkkä and Solin, Section 6.5, equations (6.68)–(6.70), pp. 90–91, where the steady-state covariance is found by setting
  the time derivative of the covariance to zero.
- Uniqueness of the stationary law and convergence from every initial law. Lead: K. Sato and M. Yamazato, *Stochastic
  Processes and their Applications* 17 (1984), 73–100, Theorems 3.1 and 4.1, pp. 82 and 86 (not read; unverified), with a
  page for weak convergence and one for the step from integrals of continuous functions vanishing at infinity to equality
  of measures.
- Existence of a solution of $dX_t = AX_t\,dt + B\,dW_t$ for every initial vector independent of $W$, which the
  uniqueness clause needs. Leads: [Strong solutions of SDEs with Lipschitz coefficients](../sde-lipschitz-exists-unique.md),
  in dimension one; [Pathwise solution of the Langevin equation](../ornstein-uhlenbeck-process/ou-path-solution.md)
  and [Pathwise Langevin equation](../ornstein-uhlenbeck-process/ou-path-solution-integral-eq.md), the one-dimensional
  pathwise construction.
- Pages for two concepts of the statement: positive semidefinite matrices, and weak convergence of probability measures
  on $\mathbb R^n$
  ([Convergence in distribution through bounded continuous functions](../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)
  states the real case).
- A single settled source for the whole statement. Leads: the book of Arnold cited below, Chapter 8 (not read;
  unverified); I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer (1991),
  Section 5.6 (not read; unverified).

## Sources

- L. Arnold, *Stochastic Differential Equations: Theory and Applications*, Wiley, 1974 (not read; unverified), for linear stochastic differential equations.
- M. Zakai and J. Snyders, "Stationary probability measures for linear differential equations driven by white noise", *Journal of Differential Equations* 8 (1970), 27–33, <https://doi.org/10.1016/0022-0396(70)90037-9> (not read; unverified).
- K. Sato and M. Yamazato, "Operator-selfdecomposable distributions as limit distributions of processes of Ornstein–Uhlenbeck type", *Stochastic Processes and their Applications* 17 (1984), 73–100, <https://doi.org/10.1016/0304-4149(84)90312-0> (not read; unverified).
- S. Särkkä and A. Solin, *Applied Stochastic Differential Equations*, Cambridge University Press, 2019, Sections 4.3 and 6.1–6.5, pp. 49–50 and 77–92.
- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Springer, 1998, Lemma 5.7.18, p. 230.
