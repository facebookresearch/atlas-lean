# Hubbard–Stratonovich Gaussian representation of the Curie–Weiss model

Completing the square in a one-dimensional Gaussian integral linearizes the quadratic Curie–Weiss spin interaction, expressing $\widetilde{Z}_N(\beta)$ as an exact integral of $\exp(N(\log\cosh(\beta y) - \frac{\beta}{2} y^2))$.

Let $N \ge 1$ and $\beta > 0$, and let $\widetilde{Z}_N(\beta) = 2^{-N} Z_N(\beta)$ be the normalized zero-field Curie–Weiss partition function on $\{-1, +1\}^N$.

**Lemma (Hubbard–Stratonovich identity and dual variational equality).**

1. (Exact Gaussian integral representation.) For every $N \ge 1$ and $\beta > 0$,

$$
\widetilde{Z}_N(\beta) = \sqrt{\frac{N \beta}{2\pi}} \int_{-\infty}^{\infty} \exp\Big(N\Big(\log\cosh(\beta y) - \frac{\beta y^2}{2}\Big)\Big)\, dy.
$$

To verify this, apply the Gaussian identity

$$
\exp\Big(\frac{a^2}{2}\Big) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^{\infty} e^{-t^2/2 + a t}\, dt
$$

with $a = \sqrt{\beta / N} \sum_{i=1}^N \sigma_i$, substitute $t = \sqrt{N\beta}\, y$, exchange the finite sum over $\sigma \in \{-1,+1\}^N$ with the integral, and factor $2^{-N}\sum_{\sigma} \exp(\beta y \sum_i \sigma_i) = \cosh(\beta y)^N$.

2. (Dual variational identity.) Define $\Phi_\beta(m) = \frac{\beta m^2}{2} - I(m)$ on $[-1, 1]$ and $\Psi_\beta(y) = \log\cosh(\beta y) - \frac{\beta y^2}{2}$ on $\mathbb{R}$. Then for every $\beta > 0$,

$$
\sup_{m \in [-1, 1]} \Phi_\beta(m) = \sup_{y \in \mathbb{R}} \Psi_\beta(y),
$$

and their sets of maximizers coincide (both equal the set of global maximizers among solutions of $m = \tanh(\beta m)$). Indeed, Legendre duality gives $\log\cosh(\beta y) = \sup_{m \in [-1, 1]} (\beta y m - I(m))$, so exchanging suprema yields

$$
\sup_{y \in \mathbb{R}} \Psi_\beta(y) = \sup_{m \in [-1, 1]} \sup_{y \in \mathbb{R}} \Big(\beta y m - \frac{\beta y^2}{2} - I(m)\Big) = \sup_{m \in [-1, 1]} \Big(\frac{\beta m^2}{2} - I(m)\Big).
$$

## Depends on

- [Curie–Weiss Hamiltonian, partition function, and Gibbs measure](curie-weiss-hamiltonian-and-gibbs-measure.md): normalized Curie–Weiss partition function $\widetilde{Z}_N(\beta)$
- [Binary Cramér rate function and magnetization-shell bounds](binary-cramer-rate-function-and-shell-bounds.md): binary Cramér rate function $I(m)$
- [Evaluation of the Gaussian integral on the real line](../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/one-dimensional-gaussian-integrals/evaluation-of-the-gaussian-integral-on-the-real.md): standard Gaussian integral $\int_{-\infty}^{\infty} e^{-x^2}\,dx = \sqrt{\pi}$

## Proof depends on

- [Curie–Weiss Hamiltonian, partition function, and Gibbs measure](curie-weiss-hamiltonian-and-gibbs-measure.md): explicit quadratic spin sum in $\widetilde{Z}_N(\beta)$
- [Binary Cramér rate function and magnetization-shell bounds](binary-cramer-rate-function-and-shell-bounds.md): Legendre conjugate identity $\sup_{m \in [-1,1]}(\theta m - I(m)) = \log\cosh\theta$
- [Evaluation of the Gaussian integral on the real line](../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/one-dimensional-gaussian-integrals/evaluation-of-the-gaussian-integral-on-the-real.md): normalization of the Gaussian integral

## Sources

- R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Springer, 1985, Chapter IV, §IV.4, Lemma IV.4.1, [doi:10.1007/978-1-4613-8533-2](https://doi.org/10.1007/978-1-4613-8533-2).
- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 2, §2.5.2, [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
