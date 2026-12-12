# Etkin–Tse–Wang Gaussian interference channel capacity within one bit

A simple Han–Kobayashi scheme, in which each private message reaches the unintended receiver at the noise level, achieves the capacity region of every two-user Gaussian interference channel to within one bit per channel use.

**Theorem (Etkin–Tse–Wang, 2008).** Consider the two-user complex Gaussian interference channel $Y_1 = h_{11}X_1 + h_{21}X_2 + Z_1$, $Y_2 = h_{12}X_1 + h_{22}X_2 + Z_2$ with fixed complex gains, independent circularly symmetric noises $Z_j \sim \mathcal{CN}(0, 1)$ that are i.i.d. over channel uses, and average power constraints $P_1, P_2 \ge 0$; here $h_{jk}$ is the gain from transmitter $j$ to receiver $k$. Rates are in bits per complex channel use, and $\mathcal{C}$ is the capacity region. There is an explicit Han–Kobayashi scheme (with time sharing) in which the private message of user $j$ is sent with power $\min\{P_j, 1/|h_{jk}|^2\}$ for $k \ne j$, with the convention $1/0 = +\infty$ (so a user whose cross gain is zero sends only private information), so that the private signal arrives at the unintended receiver at or below the noise level. Its achievable region $\mathcal{R} \subseteq \mathcal{C}$ satisfies: for every $(R_1, R_2) \in \mathcal{C}$,

$$
\bigl(\max\{R_1 - 1, 0\},\ \max\{R_2 - 1, 0\}\bigr) \in \mathcal{R},
$$

that is, the scheme achieves every rate pair of the capacity region to within one bit per channel use per user, for all channel parameters.

## Expansion

The upper bound combines the trivial single-user bounds with new genie-aided outer bounds on $R_1 + R_2$ and $2R_1 + R_2$, in which a genie gives each receiver the interference it causes plus noise, making the outer bound single-letter and Gaussian-optimal. Evaluating the Han–Kobayashi region with the noise-level private power allocation and comparing term by term shows each inner-bound constraint is within one bit (per user) of the corresponding outer-bound constraint.

Key unstated prerequisites needed before this node is ready for formalization:

- The Han–Kobayashi inner bound evaluated with Gaussian inputs and power splitting.
- Genie-aided outer bounds for the Gaussian interference channel.
- Gaussian maximum-entropy and worst-noise arguments for the outer bound.

## Depends on

- [Han–Kobayashi achievable region for the interference channel](han-kobayashi-interference-region.md)
- [Capacity of the scalar additive Gaussian noise channel](../../scalar-gaussian-channel/capacity-of-the-scalar-additive-gaussian-noise-channel.md)

## Proof depends on

- [Han–Kobayashi achievable region for the interference channel](han-kobayashi-interference-region.md)
- [Capacity of the scalar additive Gaussian noise channel](../../scalar-gaussian-channel/capacity-of-the-scalar-additive-gaussian-noise-channel.md)
- [Differential entropy and Gaussian maximum entropy](../../differential-entropy-and-gaussian-maximum-entropy.md)
- [Differential entropy of a centred normal law](../../../entropy-and-mutual-information/gaussian-entropy/gauss-entropy-eq.md)

## Sources

- R. H. Etkin, D. N. C. Tse and H. Wang, "Gaussian interference channel capacity to within one bit", *IEEE Transactions on Information Theory* 54(12) (2008), 5534–5562, [doi:10.1109/TIT.2008.2006447](https://doi.org/10.1109/TIT.2008.2006447) (main theorem).
