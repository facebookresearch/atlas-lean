# Multidimensional Brownian motion

Let $d\ge1$ and let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space.
A [standard $d$-dimensional Brownian motion](d-dimensional-brownian-motion.md) is an $\mathbb R^d$-valued process
$B=(B^1,\ldots,B^d)$ whose coordinates are independent real Brownian motions started at $0$.
Independence here is independence of the σ-fields $\sigma(B^i_t:t\ge0)$, $1\le i\le d$.
For the construction in each dimension see [independent Brownian motions on a finite product](../../coalescing-brownian-paths/of-product.md).

The process $B$ is an $(\mathcal F_t)$-Brownian motion if moreover it is
[adapted](../../../stochastic-processes/adapted-processes/measurability-at-the-current-time.md) and each increment
$B_t-B_s$, $0\le s\le t$, is independent of $\mathcal F_s$.

Let $C$ be a real symmetric positive semidefinite $d\times d$ matrix, possibly singular, and let $C^{1/2}$ be its
positive semidefinite square root. The process $B^C_t=C^{1/2}B_t$ is a Brownian motion with *covariance matrix*
$C$. In the [drift and diffusion matrix convention](brownian-motion-with-drift-and-diffusion-matrix.md), its drift
is $0$ and its diffusion matrix is $C^{1/2}$.

Path continuity and starting values are understood almost surely. Process laws below are Borel laws on the
space of continuous paths $\mathcal C([0,\infty),\mathbb R^d)$ with the topology of uniform convergence on compact
intervals. The $(i,j)$ entry of $\operatorname{Cov}(U,V)$ for random vectors $U,V$ is
$\operatorname{Cov}(U^i,V^j)$.

1. $B$ has continuous paths, $B_0=0$, and independent stationary increments with $B_t-B_s\sim\mathcal N(0,(t-s)I_d)$
   for $0\le s\le t$, where $I_d$ is the identity matrix.
2. The finite-dimensional laws of $B^C$ are centred Gaussian with

    $$\operatorname{Cov}\bigl(B^C_s,B^C_t\bigr)=\min(s,t)\,C,\qquad s,t\ge0,$$

    and conversely a continuous centred Gaussian process $X$ with $X_0=0$ and $\operatorname{Cov}(X_s,X_t)=\min(s,t)C$ has the law of $B^C$.
3. For $C=I_d$ the process $B^C$ is the standard $d$-dimensional Brownian motion; any $A\in\mathbb R^{d\times d}$ with $AA^{\mathsf T}=C$ gives a process $AB$ with the same law as $C^{1/2}B$.

## Depends on

- [$d$-dimensional Brownian motion](d-dimensional-brownian-motion.md)
- [Continuous process with independent increments relative to a filtration](../../markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/is-continuous-independent-increment-proc.md)
- [Measurability at the current time](../../../stochastic-processes/adapted-processes/measurability-at-the-current-time.md)
- [Independence on ordered time grids](../../../stochastic-processes/independent-increments/independence-on-ordered-time-grids.md)
- [Brownian motion with drift and diffusion matrix](brownian-motion-with-drift-and-diffusion-matrix.md)
- [Multivariate normal distribution](../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [Joint Gaussian laws at finite sets of times](../../../stochastic-processes/gaussian-processes/joint-gaussian-laws-at-finite-sets-of-times.md)
- [Covariance matrix of a random vector](../../../moments/variances-and-covariances/covariance-matrices/cov-matrix.md)
- [Positive elements are the squares of positive elements](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md)
- [Positive square roots are unique](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md)

## Proof depends on

- [Existence of Brownian motion](exists-is-brownian-real.md)
- [Existence of a pre-Brownian motion on path space](../../ornstein-uhlenbeck-process/exists-is-pre-brownian-real-eval.md)
- [Brownian motion as a continuous modification of pre-Brownian motion](exists-is-brownian-real-modification.md)
- [Independent real Brownian motions on a finite product space](../../coalescing-brownian-paths/of-product.md)
- [Independent π-systems generate independent σ-algebras, for any index set](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/pi-systems-and-independence/i-indep.md)
- [Independence of processes is preserved by modifications](independence-of-processes-under-modifications.md)
- [Independent real Brownian motions form a Brownian motion in $\mathbb R^d$](independent-real-brownian-motions-form-a-brownian-motion-in-rd.md)
- [Affine images of standard Brownian motion in $\mathbb R^d$](affine-images-of-standard-brownian-motion.md)
- [Independent square-integrable variables have zero covariance](../../../moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)
- [Concatenation of independent Gaussian random vectors](../../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/map-sum-equiv-prod-symm-of-indep-fun.md)
- [Linear images of multivariate Gaussians](../../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/map-to-euclidean-lin-multivariate-gaussi.md)
- [Gaussian process laws are determined by mean and covariance](../../ornstein-uhlenbeck-process/map-restrict-eq-of-covariance-eq.md)
- [Testing equality of product-space laws on finite time sets](../../../stochastic-processes/finite-dimensional-marginals-determine-the-proce/testing-equality-on-finite-time-sets.md)
- [Evaluations generate the Borel σ-algebra of continuous maps](borel-sigma-algebra-of-continuous-maps.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, multidimensional Brownian motion (definition).
- P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press (2010), Motivation, pp. 1–2, and Definition 2.1, p. 36.
- J.-F. Le Gall, *Intégration, Probabilités et Processus Aléatoires*, lecture notes, École normale supérieure, version of September 2006, Chapter 14, pp. 221–227.
