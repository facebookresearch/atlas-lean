# Shannon–Stam entropy power inequality

The entropy power of a sum of independent random vectors with finite second moments is at least the sum of their entropy powers, with equality for nondegenerate summands exactly when they are Gaussian with proportional covariance matrices.

**Theorem (Stam, 1959; Blachman, 1965).** Let $n \ge 1$. For a random vector $V$ in $\mathbb{R}^n$ with $E\lVert V \rVert^2 < \infty$ let $h(V) = -\int f \ln f \in [-\infty, \infty)$ if $V$ has a density $f$ and $h(V) = -\infty$ otherwise (finite second moment makes the integral well defined and bounded above by the Gaussian value), and let $N(V) = \frac{1}{2\pi e} e^{2h(V)/n} \in [0, \infty)$ with $e^{-\infty} = 0$. If $X$ and $Y$ are independent random vectors in $\mathbb{R}^n$ with finite second moments, then

$$
N(X + Y) \ge N(X) + N(Y).
$$

If moreover $N(X) > 0$ and $N(Y) > 0$, equality holds if and only if $X$ and $Y$ are Gaussian with nonsingular covariance matrices that are proportional.

## Expansion

If $N(X) = 0$ the inequality reduces to $h(X + Y) \ge h(Y)$, which holds because conditioning on $X$ does not increase entropy and translation preserves it; similarly if $N(Y) = 0$. For finite entropies, Stam's proof perturbs both variables by independent Gaussian noise with variances growing in proportion, $X_t = X + \sqrt{f(t)}Z_1$, $Y_t = Y + \sqrt{g(t)}Z_2$, so that the smoothed variables have finite Fisher information, and uses de Bruijn's identity to express the derivative of the entropy powers in terms of Fisher information. Stam's Fisher information inequality makes a suitable ratio monotone in $t$; as $t \to \infty$ both sides become Gaussian, where equality holds, and as $t \to 0$ the entropies converge to $h(X)$, $h(Y)$ and $h(X + Y)$ because the second moments are finite. The equality case follows from the equality case of the Fisher information inequality.

Key unstated prerequisites needed before this node is ready for formalization:

- Differential entropy of finite-second-moment random vectors with the extended-value convention and the Gaussian upper bound.
- Stam's Fisher information inequality and de Bruijn's identity for Gaussian-smoothed vectors.
- Continuity of differential entropy as the Gaussian smoothing vanishes, for finite second moments.

## Depends on

- [Differential entropy of a real random variable](../../../Probability/high-dimensional-probability/supermodularity-of-entropy-power/entropy.md)
- [Differential entropy and Gaussian maximum entropy](../../channel-coding/differential-entropy-and-gaussian-maximum-entropy.md)

## Proof depends on

- [Differential entropy of a real random variable](../../../Probability/high-dimensional-probability/supermodularity-of-entropy-power/entropy.md)
- [Differential entropy and Gaussian maximum entropy](../../channel-coding/differential-entropy-and-gaussian-maximum-entropy.md)
- [Fisher information](../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)
- [Stam–Blachman Fisher information inequality](stam-fisher-information-inequality.md)
- [de Bruijn identity](de-bruijn-identity.md)

## Sources

- A. J. Stam, "Some inequalities satisfied by the quantities of information of Fisher and Shannon", *Information and Control* 2(2) (1959), 101–112, [doi:10.1016/S0019-9958(59)90348-1](https://doi.org/10.1016/S0019-9958%2859%2990348-1) (the entropy power inequality and its proof through Fisher information).
- N. M. Blachman, "The convolution inequality for entropy powers", *IEEE Transactions on Information Theory* 11(2) (1965), 267–271, [doi:10.1109/TIT.1965.1053768](https://doi.org/10.1109/TIT.1965.1053768) (the entropy power inequality with its equality case).
- A. Dembo, T. M. Cover and J. A. Thomas, "Information theoretic inequalities", *IEEE Transactions on Information Theory* 37(6) (1991), 1501–1518, [doi:10.1109/18.104312](https://doi.org/10.1109/18.104312) (survey statement and proof of the entropy power inequality, including the regularity conventions).
