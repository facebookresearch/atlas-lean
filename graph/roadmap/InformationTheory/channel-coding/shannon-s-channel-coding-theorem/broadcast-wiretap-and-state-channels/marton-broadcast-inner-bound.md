# Marton inner bound for the broadcast channel

For any discrete memoryless broadcast channel, binning two auxiliary codebooks achieves the Marton region, whose sum rate is penalized by the mutual information between the two auxiliaries.

**Theorem (Marton, 1979).** Let $p(y_1, y_2 \mid x)$ be a discrete memoryless broadcast channel with finite alphabets and independent private messages at rates $R_1, R_2$. For any joint law $p(u, v)$ on finite alphabets and any function $x = f(u, v)$, every $(R_1, R_2)$ with

$$
R_1 < I(U; Y_1), \quad R_2 < I(V; Y_2), \quad R_1 + R_2 < I(U; Y_1) + I(V; Y_2) - I(U; V)
$$

is achievable with vanishing average error probability. With an additional common auxiliary $W$ carrying parts of both messages, the resulting region contains every previously known inner bound for the broadcast channel and equals the capacity region for degraded, less noisy and more capable channels.

## Expansion

Generate $2^{n(R_1 + \tilde R_1)}$ sequences $U^n$ and $2^{n(R_2 + \tilde R_2)}$ sequences $V^n$, split into bins indexed by the messages. Given the messages, the encoder looks for a jointly typical pair $(U^n, V^n)$ in the two selected bins, which succeeds when $\tilde R_1 + \tilde R_2 > I(U;V)$ by the mutual covering lemma, and transmits $f(U^n, V^n)$ letterwise. Each receiver decodes its own auxiliary codeword by joint typicality, which succeeds when $R_j + \tilde R_j < I(\cdot; Y_j)$; eliminating $\tilde R_j$ gives the region.

Key unstated prerequisites needed before this node is ready for formalization:

- The mutual covering lemma for pairs of independently generated codebooks.
- Joint-typicality decoding and the packing lemma.

## Depends on

- [Capacity region of the two-receiver broadcast channel](../../capacity-region-of-the-two-receiver-broadcast-channel.md)
- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

- [Capacity region of the two-receiver broadcast channel](../../capacity-region-of-the-two-receiver-broadcast-channel.md)
- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Covering lemma](../../../source-coding/covering-lemma.md)
- [Joint typicality (finite iid)](../../../source-coding/joint-typicality.md)

## Sources

- K. Marton, "A coding theorem for the discrete memoryless broadcast channel", *IEEE Transactions on Information Theory* 25(3) (1979), 306–311, [doi:10.1109/TIT.1979.1056046](https://doi.org/10.1109/TIT.1979.1056046) (main theorem).
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge University Press (2011), [doi:10.1017/CBO9781139030687](https://doi.org/10.1017/CBO9781139030687) (Chapter 8, Marton's inner bound).
