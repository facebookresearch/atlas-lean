# Burnashev reliability function with feedback

For a discrete memoryless channel with noiseless feedback and variable-length coding, the optimal error exponent at rate R is the largest divergence between channel rows times one minus R over capacity.

**Theorem (Burnashev, 1976).** Let $W$ be a discrete memoryless channel with finite alphabets, capacity $C > 0$ (in nats), and all transition probabilities positive, and let $C_1 = \max_{x, x'} D\bigl(W(\cdot \mid x) \,\|\, W(\cdot \mid x')\bigr)$ (in nats). A variable-length code with noiseless feedback has $M \ge 2$ equiprobable messages, encoding functions that may depend on the message and on past outputs, a stopping time $\tau$ of the output process with $E\tau < \infty$, and a decoder applied at time $\tau$; $P_e$ is its average error probability. For $0 < R < C$, an exponent $E$ is *achievable at rate $R$* if there are codes with $E\tau_k \to \infty$, $\ln M_k / E\tau_k \to R$ and $\liminf_k (-\ln P_{e,k}) / E\tau_k \ge E$, and the reliability function $E(R)$ is the supremum of exponents achievable at rate $R$. Then for every $0 < R < C$,

$$
E(R) = C_1 \Bigl(1 - \frac{R}{C}\Bigr).
$$

## Expansion

Achievability: a two-phase scheme sends the message with a capacity-achieving feedback code until the receiver's tentative decision is reliable, then uses feedback to confirm or deny the decision by sending one of the two inputs attaining $C_1$, which drives the error exponent of the confirmation phase to $C_1$. Converse: analyze the posterior entropy of the message as a submartingale-like process; its drift is at most $C$ while it is large and at most $C_1$ when it is small, and optional stopping bounds $E\tau$ from below by $\ln M / C + \ln(1/P_e)/C_1$ up to lower-order terms.

Key unstated prerequisites needed before this node is ready for formalization:

- Variable-length feedback codes, stopping times and the definition of the reliability function with feedback.
- Drift analysis of posterior entropy via optional stopping.
- Relative entropy between channel rows.

## Depends on

- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Relative entropy of measures](../../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Relative entropy of measures](../../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Strong converse for discrete memoryless channels](../channel-coding-strong-converse.md)

## Sources

- M. V. Burnashev, "Data transmission over a discrete channel with feedback: random transmission time", *Problems of Information Transmission* 12(4) (1976), 250–265 (main theorem).
- P. Berlin, B. Nakiboğlu, B. Rimoldi and E. Telatar, "A simple converse of Burnashev's reliability function", *IEEE Transactions on Information Theory* 55(7) (2009), 3074–3080, [doi:10.1109/TIT.2009.2021322](https://doi.org/10.1109/TIT.2009.2021322) (main theorem: the converse).
