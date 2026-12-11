# Finite-step Laplace estimate for empirical-mean concentration

Let $P$ be a Markov kernel on a nonempty Polish metric space $(E,d)$ with finite first-moment transition laws, uniform coarse curvature at least $0<\kappa\le1$, and finite, positive granularity $\sigma_\infty$. Suppose the local variance proxy $A(x)/\kappa$ is bounded above by a $C$-Lipschitz function $S:E\to\mathbb R$ with $C\ge0$.

Let $T\ge1$ and $n\ge1$ be integers, let $h:E\to\mathbb R$ be $2/(\kappa T)$-Lipschitz, and take $0<\lambda<\kappa T/\max(4C,6\sigma_\infty)$. With $P^k$ denoting the $k$-fold averaging operator and $P^0$ the identity, the estimate is

$$
P^n(e^{\lambda h})(x)\le\exp\!\left(\lambda P^n h(x)+\frac{4\lambda^2}{\kappa T^2}\sum_{k=0}^{n-1}P^k S(x)\right)
$$

for all $x\in E$. For $C=0$ the cutoff is $\kappa T/(6\sigma_\infty)$.

## Depends on

- [Ollivier–Ricci coarse curvature of a Markov kernel](ollivier-ricci-coarse-curvature.md)
- [Local diffusion and dimension of a Markov kernel](ollivier-local-diffusion-and-dimension.md)
- [Granularity of a Markov kernel](ollivier-markov-kernel-granularity.md)
- [Expectation under the chain started from a point](../../../construction-of-markov-chains/markov-expectation.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [One-step Laplace bound from local Lipschitz variance](ollivier-one-step-laplace-bound.md)
- [Lipschitz contraction and invariant measure under positive curvature](ollivier-ricci-spectral-gap-and-uniqueness.md)
- [Kantorovich–Rubinstein formula](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)

## Sources

- A. Joulin and Y. Ollivier, *Curvature, concentration and error estimates for Markov chain Monte Carlo*, Ann. Probab. 38 (2010), 2418–2442 ([DOI:10.1214/10-AOP541](https://doi.org/10.1214/10-AOP541)); [electronic reprint, arXiv:0904.1312v2](https://arxiv.org/pdf/0904.1312v2), §3.3, Lemma 10, Eq. (13), p. 23, including the $C=0$ case; the proof invokes Ollivier’s one-step bound.
