# Leung-Yan-Cheong–Hellman Gaussian wiretap capacity

For the degraded Gaussian wiretap channel with power constraint P, the secrecy capacity is the difference between the legitimate and eavesdropper Gaussian capacities.

**Theorem (Leung-Yan-Cheong–Hellman, 1978).** Let $Y_i = X_i + N_{1i}$ and $Z_i = Y_i + N_{2i}$ with $N_{1i} \sim \mathcal{N}(0, \sigma_1^2)$ and $N_{2i} \sim \mathcal{N}(0, \sigma_2^2)$ independent i.i.d. noises, $\sigma_1^2 > 0$, $\sigma_2^2 \ge 0$, and the per-codeword input power constraint $\frac1n\sum_i x_i^2 \le P$ with $P \ge 0$. A secrecy rate $R$ is achievable if there are codes with $2^{nR}$ messages $M$, with stochastic encoders allowed, whose error probability at the legitimate receiver tends to $0$ and whose leakage satisfies $\frac1n I(M; Z^n) \to 0$ (weak secrecy). The secrecy capacity (in bits per channel use) is

$$
C_s = \frac12 \log_2\!\left(1 + \frac{P}{\sigma_1^2}\right) - \frac12 \log_2\!\left(1 + \frac{P}{\sigma_1^2 + \sigma_2^2}\right),
$$

achieved by Gaussian codebooks.

## Expansion

Achievability applies Wyner's wiretap coding to Gaussian random codebooks of power $P - \delta$, with codewords violating the per-codeword power constraint expurgated, and lets $\delta \to 0$. The converse bounds $I(X;Y) - I(X;Z) = I(X; Y \mid Z)$ for the degraded channel and maximizes over input laws with second moment at most $P$; the entropy power inequality (or the worst-noise argument) shows that the Gaussian input is optimal. The theorem is stated for weak secrecy; strong secrecy and expected (rather than per-codeword) power constraints are separate formulations.

Key unstated prerequisites needed before this node is ready for formalization:

- Wyner's wiretap capacity for degraded channels, extended to continuous alphabets with a power constraint.
- Gaussian maximum-entropy bounds and the entropy power inequality.

## Depends on

- [Capacity of the scalar additive Gaussian noise channel](../../scalar-gaussian-channel/capacity-of-the-scalar-additive-gaussian-noise-channel.md)

## Proof depends on

- [Capacity of the scalar additive Gaussian noise channel](../../scalar-gaussian-channel/capacity-of-the-scalar-additive-gaussian-noise-channel.md)
- [Differential entropy and Gaussian maximum entropy](../../differential-entropy-and-gaussian-maximum-entropy.md)
- [Wyner wiretap channel secrecy capacity](wyner-wiretap-channel.md)
- [Shannon–Stam entropy power inequality](../../../entropy-and-mutual-information/differential-entropy-and-entropy-power/shannon-stam-entropy-power-inequality.md)

## Sources

- S. K. Leung-Yan-Cheong and M. E. Hellman, "The Gaussian wire-tap channel", *IEEE Transactions on Information Theory* 24(4) (1978), 451–456, [doi:10.1109/TIT.1978.1055917](https://doi.org/10.1109/TIT.1978.1055917) (main theorem).
