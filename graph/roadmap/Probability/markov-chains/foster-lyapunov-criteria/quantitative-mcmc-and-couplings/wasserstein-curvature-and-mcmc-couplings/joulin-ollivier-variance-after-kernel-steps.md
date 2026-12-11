# Variance after finitely many steps of a positively curved kernel

Let $P$ be a Markov kernel on a nonempty Polish metric space $(E,d)$ with finite first-moment transition laws and a uniform coarse Ricci curvature lower bound $0<\kappa\le1$. Let $A(x)$ be the local Lipschitz variance scale. For an integer $n\ge1$ and a Lipschitz $f:E\to\mathbb R$, whenever the variances and integrals are finite, one has pointwise

$$
P^n(f^2)(x)-(P^n f(x))^2\le\|f\|_{\mathrm{Lip}}^2\sum_{k=0}^{n-1}(1-\kappa)^{2(n-1-k)}P^k A(x).
$$

Here $P^k h(x)$ is the integral of $h$ against the $k$-step transition probability from $x$, with $P^0h(x)=h(x)$: a lower Lebesgue integral, possibly $+\infty$, for the nonnegative functions $f^2$ and $A$, and a real Bochner integral for $f$. No bound on the support diameters is needed for this variance estimate.

## Depends on

- [Ollivier–Ricci coarse curvature of a Markov kernel](ollivier-ricci-coarse-curvature.md)
- [Local diffusion and dimension of a Markov kernel](ollivier-local-diffusion-and-dimension.md)
- [Expectation under the chain started from a point](../../../construction-of-markov-chains/markov-expectation.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Local diffusion and dimension of a Markov kernel](ollivier-local-diffusion-and-dimension.md)
- [Lipschitz contraction and invariant measure under positive curvature](ollivier-ricci-spectral-gap-and-uniqueness.md)
- [Kantorovich–Rubinstein formula](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)

## Sources

- A. Joulin and Y. Ollivier, *Curvature, concentration and error estimates for Markov chain Monte Carlo*, Ann. Probab. 38 (2010), 2418–2442 ([DOI:10.1214/10-AOP541](https://doi.org/10.1214/10-AOP541)); [electronic reprint, arXiv:0904.1312v2](https://arxiv.org/pdf/0904.1312v2), §3.2, Lemma 9, Eq. (11), p. 21.
