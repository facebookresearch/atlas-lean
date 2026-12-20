# Johansson's theorem: Tracy–Widom fluctuations of exponential last-passage percolation

Let $H(M,N)$ be the [rate-one exponential last-passage time](exponential-last-passage-percolation/rate-one-exponential-last-passage-time.md). Fix a real $\gamma\ge1$. Let $a_N,d_N$ be real sequences such that $M_N=\gamma N+a_N$ is a positive integer for all sufficiently large $N$, and

$$
a_N=O(N^{1/3}),\qquad d_N-(1+\gamma^{-1/2})a_N=o(N^{1/3}).
$$

For every real $s$,

$$
\lim_{N\to\infty}\mathbb P\!\left[
\frac{H(M_N,N)-(1+\sqrt\gamma)^2N-d_N}
{\gamma^{-1/6}(1+\sqrt\gamma)^{4/3}N^{1/3}}\le s\right]
= F_2(s).
$$

Here $F_2$ is the GUE Tracy–Widom CDF, given by the Airy Fredholm determinant or, equivalently, the Hastings–McLeod Painlevé II formula. The diagonal case has $\gamma=1$ and $a_N=d_N=0$, centering $4N$ and scale $2^{4/3}N^{1/3}$.

## Depends on

- [Rate-one exponential last-passage time](exponential-last-passage-percolation/rate-one-exponential-last-passage-time.md)
- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](../../point-processes/determinantal-spectral-processes/airy-kernel-and-tracy-widom-f2-distribution.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Real power](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Distribution function of a real random variable](../../distributions/distribution-functions/properties-of-distribution-functions/distribution-function-properties.md)

## Proof depends on

- [Finite Laguerre Fredholm formula in edge coordinates](exponential-last-passage-percolation/laguerre-edge-fredholm-formula.md)
- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](../../point-processes/determinantal-spectral-processes/airy-kernel-and-tracy-widom-f2-distribution.md)
- [Hadamard’s inequality for positive semidefinite matrices](../../../LinearAlgebra/positive-definite-matrices/hadamard-s-inequality-and-determinant-bounds-for/hadamard-s-determinant-inequality/det-re-le-prod-diag-re.md)

## Expansion

State the steepest-descent asymptotics of the Laguerre kernel in the edge coordinates of Eq. (1.23), including the scale factor in that finite Fredholm formula. Isolate the continuous half-line Fredholm limit using a bound on the diagonal integrals and uniform control of the diagonal tails, together with the determinant estimate used in (3.10). Johansson’s proof on p. 443 points to Lemma 3.1, pp. 454–456, for the discrete truncation argument; the continuous limit needs its own justification, not just pointwise kernel convergence. Keep the centering correction for the permitted rectangular perturbations.

## Sources

- K. Johansson, *Shape Fluctuations and Random Matrices*, Commun. Math. Phys. 209 (2000), 437–476, [DOI](https://doi.org/10.1007/s002200050027), §1, Theorem 1.6 and Eq. (1.22), pp. 442–443, for the fixed-aspect limit with perturbations; Eq. (1.17), p. 441, for $H$; and Eqs. (1.8)–(1.9), pp. 439–440, for $F=F_2$. The proof on p. 443 refers to Lemma 3.1, pp. 454–456, including the determinant bound (3.10) and truncation estimates.
