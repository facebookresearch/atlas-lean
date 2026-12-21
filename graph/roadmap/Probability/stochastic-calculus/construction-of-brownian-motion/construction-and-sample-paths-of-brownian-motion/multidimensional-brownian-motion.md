# Multidimensional Brownian motion

Let $d\ge1$ and let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space. A $d$-dimensional standard Brownian motion is an $\mathbb R^d$-valued process $B=(B^1,\ldots,B^d)$ such that the coordinates $B^1,\ldots,B^d$ are independent real [Brownian motions](exists-is-brownian-real.md) started at $0$. With respect to the filtration it is an $(\mathcal F_t)$-Brownian motion if moreover it is adapted and each increment $B_t-B_s$, $0\le s\le t$, is independent of $\mathcal F_s$.

For a positive semidefinite $d\times d$ matrix $C$, with positive semidefinite square root $C^{1/2}$, the process $B^C_t=C^{1/2}B_t$ is a Brownian motion with covariance matrix $C$. The following hold:

1. $B$ has continuous paths, $B_0=0$, and independent stationary increments with $B_t-B_s\sim\mathcal N(0,(t-s)I_d)$.
2. The finite-dimensional laws of $B^C$ are centred Gaussian with

    $$\operatorname{Cov}\bigl(B^C_s,B^C_t\bigr)=\min(s,t)\,C,\qquad s,t\ge0,$$

    and conversely a continuous centred Gaussian process $X$ with $X_0=0$ and $\operatorname{Cov}(X_s,X_t)=\min(s,t)C$ has the law of $B^C$.
3. For $C=I_d$ the process $B^C$ is the standard $d$-dimensional Brownian motion; any $A\in\mathbb R^{d\times d}$ with $AA^{\mathsf T}=C$ gives a process $AB$ with the same law as $C^{1/2}B$.

## Depends on

- [Existence of Brownian motion](exists-is-brownian-real.md)
- [Positive elements are the squares of positive elements](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md)
- [Positive square roots are unique](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md)
- [$d$-dimensional Brownian motion](d-dimensional-brownian-motion.md)

## Proof depends on

- [Independent π-systems generate independent σ-algebras, for any index set](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/pi-systems-and-independence/i-indep.md)
- [Independent real Brownian motions form a Brownian motion in $\mathbb R^d$](independent-real-brownian-motions-form-a-brownian-motion-in-rd.md)
- [Affine images of standard Brownian motion in $\mathbb R^d$](affine-images-of-standard-brownian-motion.md)
- [Covariance correlation eq zero of indep Fun](../../../moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)
- [Concatenation of independent Gaussian random vectors](../../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/map-sum-equiv-prod-symm-of-indep-fun.md)
- [Linear images of multivariate Gaussians](../../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/map-to-euclidean-lin-multivariate-gaussi.md)
- [Gaussian process laws are determined by mean and covariance](../../ornstein-uhlenbeck-process/map-restrict-eq-of-covariance-eq.md)

## Expansion

The first sentence of the statement is the definition of a standard
[$d$-dimensional Brownian motion](d-dimensional-brownian-motion.md). A full expansion still needs the following.

- Conventions: from independence of the vectors of finitely many values of the coordinates, as in the definition, to
  independence of the σ-fields they generate:
  [Independent π-systems generate independent σ-algebras, for any index set](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/pi-systems-and-independence/i-indep.md).
  From almost surely continuous coordinates, as in the definition, to the hypotheses of
  [Independent real Brownian motions form a Brownian motion in $\mathbb R^d$](independent-real-brownian-motions-form-a-brownian-motion-in-rd.md),
  which ask every path to be continuous. From its conclusion to properties (1)–(4) of a
  [Brownian motion with drift and diffusion matrix](brownian-motion-with-drift-and-diffusion-matrix.md) with drift
  $0$ and diffusion matrix $I_d$, the hypothesis of
  [Affine images of standard Brownian motion in $\mathbb R^d$](affine-images-of-standard-brownian-motion.md).
- The filtered clause, an $(\mathcal F_t)$-Brownian motion. Leads: the book of Karatzas and Shreve cited below; Le
  Gall's notes, Proposition 14.4.1 (iii), p. 227;
  [Continuous process with independent increments](../../markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/is-continuous-independent-increment-proc.md).
- The name *Brownian motion with covariance matrix $C$* for $C^{1/2}B$. Leads:
  [Brownian motion with drift and diffusion matrix](brownian-motion-with-drift-and-diffusion-matrix.md) and
  [Affine images of standard Brownian motion in $\mathbb R^d$](affine-images-of-standard-brownian-motion.md).
- Item 2, first half, the centred Gaussian finite-dimensional laws of $B^C$ with
  $\operatorname{Cov}(B^C_s, B^C_t) = \min(s, t)\,C$:
  [Covariance correlation eq zero of indep Fun](../../../moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)
  for $\operatorname{Cov}(B_s, B_t - B_s) = 0$, with the conventions above.
- Item 2, converse, and item 3, including singular $C$: the law of a process with continuous paths in
  $\mathbb R^d$ on $[0, \infty)$ is determined by its finite-dimensional laws. Leads:
  [Continuous-path laws are determined by finite-dimensional marginals](../../../convergence-of-measures/weak-convergence-in-the-space-of-continuous-func/continuous-path-measure-ext-of-finset-ev.md)
  (real-valued paths on $[0, T]$); Le Gall's notes, Lemme 14.3.1 and the paragraph after Définition 14.3.1,
  pp. 226–227.
- Existence in every dimension: Le Gall's notes, Théorème 14.2.1, pp. 222–225. Leads:
  [Of Product](../../coalescing-brownian-paths/of-product.md), which gives $n$ independent real Brownian motions on a
  product space, and
  [Brownian motion as a continuous modification of pre-Brownian motion](exists-is-brownian-real-modification.md); from
  their coordinates to the hypotheses of
  [Independent real Brownian motions form a Brownian motion in $\mathbb R^d$](independent-real-brownian-motions-form-a-brownian-motion-in-rd.md).

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, multidimensional Brownian motion (definition).
- P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press (2010), Motivation, pp. 1–2, and Definition 2.1, p. 36.
- J.-F. Le Gall, *Intégration, Probabilités et Processus Aléatoires*, lecture notes, École normale supérieure, version of September 2006, Chapter 14, pp. 221–227.
