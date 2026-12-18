# The Gaussian backward channel bounds the Gaussian rate-distortion function from above

Let $\sigma^2 > 0$ and $0 < D < \sigma^2$. Take independent real random variables $\hat X$ with law $N(0, \sigma^2 - D)$ and $Z$
with law $N(0, D)$, and put $X = \hat X + Z$. Then $X$ has law $N(0, \sigma^2)$, the squared-error distortion is
$\mathbb E (X - \hat X)^2 = D$, and

$$I(X; \hat X) = \tfrac12 \log_2 \frac{\sigma^2}{D} \ \text{bits}.$$

Hence the rate-distortion function of the source $N(0, \sigma^2)$ under squared error, the infimum of $I(X; \hat X)$ over joint
laws of $(X, \hat X)$ with source marginal $N(0, \sigma^2)$ and $\mathbb E (X - \hat X)^2 \le D$, is at most
$\tfrac12 \log_2(\sigma^2 / D)$.

The mutual information is symmetric, and $I(\hat X; \hat X + Z) = \tfrac12 \log_2\big(1 + (\sigma^2 - D)/D\big)$ by the [mutual information of a Gaussian input through a scalar Gaussian channel](../../channel-coding/gaussian-mimo-channel/log-determinant-mutual-information-of-a-gaussian/measure-mutual-information-gaussian-inpu-5.md)
with gain $1$, input variance $\sigma^2 - D$ and noise variance $D$.

## Expansion

Proof prerequisites:

- [Measure Mutual Information gaussian Input fin one](../../channel-coding/gaussian-mimo-channel/log-determinant-mutual-information-of-a-gaussian/measure-mutual-information-gaussian-inpu-5.md)

## Sources

- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd edition, Wiley, 2006, Chapter 10 (the rate-distortion function of a Gaussian source).
