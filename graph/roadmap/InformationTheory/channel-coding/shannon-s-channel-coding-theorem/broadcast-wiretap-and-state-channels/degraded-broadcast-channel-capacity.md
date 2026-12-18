# Bergmans–Gallager degraded broadcast channel capacity

For a degraded discrete memoryless broadcast channel, superposition coding achieves the capacity region, which is described by one auxiliary cloud-center variable.

**Theorem (Bergmans, 1973; Gallager, 1974).** Let $(\mathcal{X}, p(y_1, y_2 \mid x), \mathcal{Y}_1 \times \mathcal{Y}_2)$ be a discrete memoryless broadcast channel with finite alphabets that is stochastically degraded: there is a channel $p'(y_2 \mid y_1)$ with $p(y_2 \mid x) = \sum_{y_1} p(y_1 \mid x)\, p'(y_2 \mid y_1)$ for all $x, y_2$. With independent messages at rates $R_1$ (to receiver 1) and $R_2$ (to receiver 2), in bits per channel use, and vanishing average error probability, the capacity region is the set of $(R_1, R_2) \in \mathbb{R}_{\ge 0}^2$ such that

$$
R_2 \le I(U; Y_2), \qquad R_1 \le I(X; Y_1 \mid U)
$$

for some joint law $p(u)p(x \mid u)$ on a finite alphabet $\mathcal{U} \times \mathcal{X}$, and it suffices to take $|\mathcal{U}| \le \min\{|\mathcal{X}|, |\mathcal{Y}_1|, |\mathcal{Y}_2|\} + 1$.

## Expansion

Since the capacity region of a broadcast channel depends only on its conditional marginals $p(y_1 \mid x)$ and $p(y_2 \mid x)$, one may replace the channel by the physically degraded channel $X \to Y_1 \to Y_2$ with the same marginals. Achievability (Bergmans): generate $2^{nR_2}$ cloud centers $U^n$ and, around each, $2^{nR_1}$ satellite codewords $X^n$; receiver 2 decodes the cloud, receiver 1 decodes the cloud and then the satellite. The converse (Gallager) sets $U_i = (M_2, Y_1^{i-1})$, uses Fano's inequality at both receivers, and uses physical degradedness to show that $Y_2^{i-1}$ is a degraded version of $Y_1^{i-1}$, so that $I(M_2; Y_{2i} \mid Y_2^{i-1}) \le I(M_2, Y_1^{i-1}; Y_{2i})$. The cardinality bound with all three minima is the one stated in the cited textbook theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- Superposition coding and the packing lemma.
- Fano's inequality and the Csiszár sum identity used in single-letterization.
- Stochastic versus physical degradedness (the capacity region depends only on the marginals).

## Depends on

- [Capacity region of the two-receiver broadcast channel](../../capacity-region-of-the-two-receiver-broadcast-channel.md)
- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

- [Capacity region of the two-receiver broadcast channel](../../capacity-region-of-the-two-receiver-broadcast-channel.md)
- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Fano's inequality](../../../information-inequalities/fano-s-inequality/fano-inequality.md)
- [Chain rule for mutual information](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-chain-rule.md)

## Sources

- P. P. Bergmans, "Random coding theorem for broadcast channels with degraded components", *IEEE Transactions on Information Theory* 19(2) (1973), 197–207, [doi:10.1109/TIT.1973.1054980](https://doi.org/10.1109/TIT.1973.1054980) (achievability by superposition coding).
- R. G. Gallager, "Capacity and coding for degraded broadcast channels", *Problemy Peredachi Informatsii* 10(3) (1974), 3–14 (converse).
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge University Press (2011), [doi:10.1017/CBO9781139030687](https://doi.org/10.1017/CBO9781139030687) (Chapter 5, the theorem on the capacity region of the degraded broadcast channel, including the cardinality bound with the minimum of the three alphabet sizes).
