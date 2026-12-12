# Guo–Shamai–Verdú I-MMSE relation

For a Gaussian channel with independent white noise, the derivative of the input-output mutual information with respect to the signal-to-noise ratio equals one half of the minimum mean-square error of estimating the noiseless channel output, for every input distribution with finite second moment.

**Theorem (Guo–Shamai–Verdú, 2005).** Let $X$ be a real random variable with $E X^2 < \infty$, let $N \sim \mathcal{N}(0, 1)$ be independent of $X$, and for $\mathrm{snr} \ge 0$ let $Y = \sqrt{\mathrm{snr}}\, X + N$. Let $\mathrm{mmse}(\mathrm{snr}) = E\bigl[(X - E[X \mid Y])^2\bigr]$. Then $I(\mathrm{snr}) = I(X; Y)$ (in nats) is differentiable on $(0, \infty)$ and

$$
\frac{d}{d\,\mathrm{snr}} I(\mathrm{snr}) = \frac12\, \mathrm{mmse}(\mathrm{snr}),
$$

with the right derivative at $\mathrm{snr} = 0$ equal to $\tfrac12 \operatorname{Var}(X)$. Vector version: if $X$ is a random vector in $\mathbb{R}^k$ with $E\lVert X \rVert^2 < \infty$, $H$ is a fixed real $m \times k$ matrix, $N \sim \mathcal{N}(0, I_m)$ is independent of $X$, and $Y = \sqrt{\mathrm{snr}}\, H X + N$, then

$$
\frac{d}{d\,\mathrm{snr}} I(X; Y) = \frac12\, E\bigl[\lVert H X - E[H X \mid Y] \rVert^2\bigr].
$$

## Expansion

One proof represents a small increment of SNR as an extra independent Gaussian observation and expands $I$ to first order: the incremental channel is a weak Gaussian channel whose mutual information is half the conditional variance times the increment. Another uses de Bruijn's identity with the relation between the Fisher information of $Y$ and the MMSE. Both require differentiation under expectations, justified by the finite second moment; the vector case is the same computation with the white unit-covariance noise, under which the trace of the error covariance of $HX$ appears.

Key unstated prerequisites needed before this node is ready for formalization:

- Minimum mean-square error estimation and conditional variance.
- Mutual information of Gaussian channels with arbitrary inputs and its continuity in SNR.
- De Bruijn's identity (Fisher information form).

## Depends on

- [Capacity of the scalar additive Gaussian noise channel](../../channel-coding/scalar-gaussian-channel/capacity-of-the-scalar-additive-gaussian-noise-channel.md)
- [Mutual information of a finite joint law](../conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

- [Capacity of the scalar additive Gaussian noise channel](../../channel-coding/scalar-gaussian-channel/capacity-of-the-scalar-additive-gaussian-noise-channel.md)
- [Mutual information of a finite joint law](../conditional-mutual-information/finite-mutual-information.md)
- [de Bruijn identity](de-bruijn-identity.md)
- [Fisher information](../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)

## Sources

- D. Guo, S. Shamai (Shitz) and S. Verdú, "Mutual information and minimum mean-square error in Gaussian channels", *IEEE Transactions on Information Theory* 51(4) (2005), 1261–1282, [doi:10.1109/TIT.2005.844072](https://doi.org/10.1109/TIT.2005.844072) (main theorems).
