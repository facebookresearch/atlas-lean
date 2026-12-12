# Schalkwijk–Kailath feedback coding scheme

With noiseless feedback on the additive white Gaussian noise channel, a linear scheme that keeps transmitting the receiver's estimation error achieves every rate below capacity with doubly exponentially decaying error probability.

**Theorem (Schalkwijk–Kailath, 1966).** Consider the discrete-time channel $Y_i = X_i + Z_i$ with i.i.d. $Z_i \sim \mathcal{N}(0, \sigma^2)$, $\sigma^2 > 0$, independent of the message, an expected average power constraint $\frac1n\sum_{i=1}^n E X_i^2 \le P$ with $P > 0$ (the expectation over the uniformly distributed message and the noise), and noiseless, instantaneous feedback of $Y_1, \ldots, Y_{i-1}$ to the encoder before it sends $X_i$. Let $C = \tfrac12 \log_2(1 + P/\sigma^2)$. For every $0 < R < C$ there are feedback codes with $\lceil 2^{nR} \rceil$ equiprobable messages whose average error probability $P_e^{(n)}$ satisfies

$$
P_e^{(n)} \le \exp\bigl(-c\, 2^{2n(C - R)}\bigr)
$$

for a constant $c > 0$ depending on $R$, $P$ and $\sigma^2$ and all large $n$, so the error probability decays doubly exponentially in $n$.

## Expansion

Map the message to a point $\theta$ of a uniform grid of $\lceil 2^{nR} \rceil$ points in a fixed interval; $\theta$ is a finite message point, not a Gaussian random variable. The first transmission sends $\theta$ scaled to power about $P$; at each later step the encoder sends a scaled version of the receiver's current linear estimation error of $\theta$, which the receiver uses to update its estimate linearly. Given $\theta$, the estimation error after $n$ steps is a fixed linear combination of the Gaussian noise samples, hence exactly Gaussian with variance of order $2^{-2nC}$, because each step reduces it by the factor $\sigma^2/(P + \sigma^2) = 2^{-2C}$. Comparing with the grid spacing of order $2^{-nR}$ gives the Gaussian tail bound $Q(c' 2^{n(C - R)})$, which is doubly exponential; the power constraint holds in expectation over the uniformly distributed message.

Key unstated prerequisites needed before this node is ready for formalization:

- Linear minimum-mean-square-error estimation of a Gaussian parameter from noisy linear observations.
- Gaussian tail bound $Q(t) \le \tfrac12 e^{-t^2/2}$.

## Depends on

- [Capacity of the scalar additive Gaussian noise channel](../../scalar-gaussian-channel/capacity-of-the-scalar-additive-gaussian-noise-channel.md)

## Proof depends on

- [Capacity of the scalar additive Gaussian noise channel](../../scalar-gaussian-channel/capacity-of-the-scalar-additive-gaussian-noise-channel.md)
- [Gallager's coding theorem, rate form](../../random-coding-bound-and-gallager-s-exponent/exists-code-avg-error-le-exp-rate.md)

## Sources

- J. P. M. Schalkwijk and T. Kailath, "A coding scheme for additive noise channels with feedback I: No bandwidth constraint", *IEEE Transactions on Information Theory* 12(2) (1966), 172–182, [doi:10.1109/TIT.1966.1053879](https://doi.org/10.1109/TIT.1966.1053879) (main theorem).
