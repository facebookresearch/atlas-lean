# Independent real Brownian motions form a Brownian motion in $\mathbb R^d$

Let $d \ge 1$, and let $B^1, \dots, B^d$ be real processes $(B^i_t)_{t \ge 0}$ on a probability space
$(\Omega, \mathcal F, P)$ that are [independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
(the σ-fields $\sigma(B^i_t : t \ge 0)$, $i = 1, \dots, d$, are independent) and such that each $B^i$ is a real
Brownian motion started at $0$ in the following sense:

- $B^i_0 = 0$ almost surely;
- for every integer $p \ge 1$ and all reals $0 = t_0 < t_1 < \dots < t_p$ the random variables
  $B^i_{t_1}, B^i_{t_2} - B^i_{t_1}, \dots, B^i_{t_p} - B^i_{t_{p-1}}$ are independent, and for each
  $j \in \{1, \dots, p\}$ the variable $B^i_{t_j} - B^i_{t_{j-1}}$ is [normal](../../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md) with mean $0$
  and variance $t_j - t_{j-1}$;
- for every $\omega \in \Omega$ the function $t \mapsto B^i_t(\omega)$ is continuous.

Then the process $B_t = (B^1_t, \dots, B^d_t)$, $t \ge 0$, with values in $\mathbb R^d$, is a Brownian motion in
$\mathbb R^d$ started at $0$:

- $B_0 = 0$ almost surely;
- for every integer $p \ge 1$ and all reals $0 = t_0 < t_1 < \dots < t_p$ the random vectors
  $B_{t_1}, B_{t_2} - B_{t_1}, \dots, B_{t_p} - B_{t_{p-1}}$ are independent, and for each $j \in \{1, \dots, p\}$
  the vector $B_{t_j} - B_{t_{j-1}}$ is a centred [Gaussian vector](../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md) with covariance matrix
  $(t_j - t_{j-1}) I_d$, where $I_d$ is the $d \times d$ identity matrix;
- for every $\omega \in \Omega$ the function $t \mapsto B_t(\omega)$ is continuous.

## Depends on

- [Independence of σ-fields, random variables and events](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Gaussian (normal) distribution on the real line](../../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Multivariate normal distribution](../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)

## Proof depends on

- [I Indep Fun consequences](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-consequences.md)
- [Independence of a doubly indexed family from independence within and across its rows](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-uncurry.md)
- [Concatenation of independent Gaussian random vectors](../../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/map-sum-equiv-prod-symm-of-indep-fun.md)
- [A map into a product space is continuous iff each coordinate function is continuous](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md)

## Sources

- J.-F. Le Gall, *Intégration, Probabilités et Processus Aléatoires*, lecture notes, École normale supérieure, version of September 2006 (248 pages), Définition 14.1.1 (p. 221), properties (P1) and (P2), and the end of the proof of Théorème 14.2.1 (p. 225), which passes from dimension one to dimension $d$ in this way.
