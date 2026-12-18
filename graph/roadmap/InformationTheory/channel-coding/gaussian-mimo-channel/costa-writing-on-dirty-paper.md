# Costa writing on dirty paper

For a Gaussian channel with additive Gaussian interference known noncausally to the encoder, the capacity equals that of the interference-free Gaussian channel, achieved by Gelfand–Pinsker coding with a linear auxiliary.

**Theorem (Costa, 1983).** Consider the channel $Y_i = X_i + S_i + Z_i$, where $S_i \sim \mathcal{N}(0, Q)$ and $Z_i \sim \mathcal{N}(0, N)$ are independent i.i.d. sequences with $Q \ge 0$ and $N > 0$, independent of the message; the whole interference sequence $S^n$ is known to the encoder before transmission but not to the decoder, and every codeword satisfies the per-codeword power constraint $\frac1n\sum_i x_i^2 \le P$ with $P \ge 0$. The capacity (in bits per channel use) is

$$
C = \frac12 \log_2\!\left(1 + \frac{P}{N}\right),
$$

independent of $Q$. For $P = 0$ the capacity is $0$; for $P > 0$ it is achieved in the Gelfand–Pinsker formula by $U = X + \alpha S$ with $X \sim \mathcal{N}(0, P)$ independent of $S$ and $\alpha = P/(P + N)$.

## Expansion

The converse is immediate: the capacity cannot exceed that of the channel with $S$ known also at the decoder, which is the Gaussian capacity $\frac12 \log_2(1 + P/N)$. For achievability with $P > 0$, evaluate $I(U;Y) - I(U;S)$ for the stated jointly Gaussian choice, all of whose covariance matrices are nonsingular when $Q > 0$ (for $Q = 0$ the channel is the ordinary Gaussian channel); with $\alpha = P/(P + N)$ the difference equals $\tfrac12 \log_2(1 + P/N)$. The Gelfand–Pinsker coding theorem is applied to these continuous alphabets by discretization, using Gaussian codebook distributions of power $P - \delta$ and discarding (expurgating) the rare codewords that violate the per-codeword constraint, then letting $\delta \to 0$.

Key unstated prerequisites needed before this node is ready for formalization:

- Gelfand–Pinsker capacity extended to Gaussian alphabets with an input power constraint.
- Mutual information of jointly Gaussian variables and linear minimum-mean-square-error estimation.

## Depends on

- [Capacity of the scalar additive Gaussian noise channel](../scalar-gaussian-channel/capacity-of-the-scalar-additive-gaussian-noise-channel.md)
- [Gelfand–Pinsker channel with state known at the encoder](../shannon-s-channel-coding-theorem/broadcast-wiretap-and-state-channels/gelfand-pinsker-channel-with-state.md)

## Proof depends on

- [Capacity of the scalar additive Gaussian noise channel](../scalar-gaussian-channel/capacity-of-the-scalar-additive-gaussian-noise-channel.md)
- [Gelfand–Pinsker channel with state known at the encoder](../shannon-s-channel-coding-theorem/broadcast-wiretap-and-state-channels/gelfand-pinsker-channel-with-state.md)
- [Differential entropy of a centred normal law](../../entropy-and-mutual-information/gaussian-entropy/gauss-entropy-eq.md)
- [Differential entropy and Gaussian maximum entropy](../differential-entropy-and-gaussian-maximum-entropy.md)

## Sources

- M. H. M. Costa, "Writing on dirty paper", *IEEE Transactions on Information Theory* 29(3) (1983), 439–441, [doi:10.1109/TIT.1983.1056659](https://doi.org/10.1109/TIT.1983.1056659) (main theorem).
