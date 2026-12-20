# Finite exponential last-passage law and the Laguerre ensemble

Let $M\ge N\ge1$ be integers, and let $H(M,N)$ be the [rate-one exponential last-passage time](rate-one-exponential-last-passage-time.md). For every real $t\ge0$,

$$
\mathbb P[H(M,N)\le t] = \frac{1}{Z_{M,N}}
\int_{[0,t]^N}\prod_{1\le i<j\le N}(x_i-x_j)^2
\prod_{j=1}^N x_j^{M-N}e^{-x_j}\,d^Nx,
$$

where $d^Nx$ is the $N$-fold product of Lebesgue measure on the real line and $Z_{M,N}$ is the integral of the same density factor on $[0,\infty)^N$. Here $x^0=1$ and the pair product is empty when $N=1$. This is the largest-eigenvalue distribution of the complex Laguerre (Wishart) ensemble with this density normalization; it includes the square ensemble $M=N$.

## Depends on

- [Rate-one exponential last-passage time](rate-one-exponential-last-passage-time.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): the product Lebesgue measure $d^Nx$.
- [Distribution function of a real random variable](../../../distributions/distribution-functions/properties-of-distribution-functions/distribution-function-properties.md)
- [Largest eigenvalue of a Hermitian matrix](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/lambda-max.md)

## Proof depends on

- [Geometric number of trials](../../../distributions/discrete/geometric-distribution/geometric-trials-pmf.md): subtract one trial for the convention in Eq. (1.13).
- [Joint law of a finite independent family of random variables](../../../foundations/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Continuous mapping theorem](../../../convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous.md)

## Expansion

State the top-row and path-sum identity in the Robinson–Schensted–Knuth correspondence for integer arrays (§2.1, Lemmas 2.1–2.3), and the finite geometric last-passage law in Proposition 1.3, Eq. (1.13). For the limit in Proposition 1.4, p. 441, isolate the rescaled geometric-to-exponential law and its passage to a finite independent array before mapping through the maximum of path sums. Record the finite-rectangle Riemann-sum convergence and normalization in that proof.

## Sources

- K. Johansson, *Shape Fluctuations and Random Matrices*, Commun. Math. Phys. 209 (2000), 437–476, [DOI](https://doi.org/10.1007/s002200050027), §1, Proposition 1.4 and Eq. (1.18), p. 441, and Remark 1.5, p. 442, for the CDF and its Laguerre interpretation. Proposition 1.3, Eq. (1.13), p. 440, and §2.1, pp. 445–448, give the discrete correspondence and finite geometric law used in the proof.
