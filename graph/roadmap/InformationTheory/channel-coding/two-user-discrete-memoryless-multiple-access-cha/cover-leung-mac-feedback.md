# Cover–Leung achievable region for the MAC with feedback

With noiseless feedback to both senders, a block-Markov scheme in which the senders decode each other's messages and cooperate to resolve the receiver's residual uncertainty achieves the Cover–Leung region for the two-user multiple-access channel.

**Theorem (Cover–Leung, 1981).** Let $p(y \mid x_1, x_2)$ be a two-user discrete memoryless multiple-access channel with finite alphabets, and suppose both senders receive the output $Y$ through noiseless instantaneous feedback. Every rate pair $(R_1, R_2)$ satisfying

$$
R_1 < I(X_1; Y, X_2 \mid U), \quad R_2 < I(X_2; Y, X_1 \mid U), \quad R_1 + R_2 < I(X_1, X_2; Y)
$$

for some joint law $p(u)p(x_1 \mid u)p(x_2 \mid u)$ with $U$ on a finite alphabet is achievable with feedback. For the binary erasure multiple-access channel $Y = X_1 + X_2$ (real addition, binary inputs), this region strictly contains the capacity region without feedback.

## Expansion

Encoding at time $i$ may depend on the sender's own message and on the fed-back outputs $Y^{i-1}$. In each block, each sender decodes the other sender's fresh message from its own input and the fed-back outputs, which is possible under the first two constraints; under the law $p(u)p(x_1 \mid u)p(x_2 \mid u)$ the inputs are conditionally independent given $U$, so $I(X_1; Y, X_2 \mid U) = I(X_1; X_2 \mid U) + I(X_1; Y \mid X_2, U) = I(X_1; Y \mid X_2, U)$. In the next block both senders know both previous messages and jointly transmit the cloud center $U$ that resolves the receiver's list of candidate message pairs, while superimposing fresh information; the receiver decodes backward, block by block from the last. The strict improvement for the binary erasure MAC follows by evaluating the region with a suitable binary $U$.

Key unstated prerequisites needed before this node is ready for formalization:

- Block Markov superposition coding and backward decoding.
- Capacity region of the two-user multiple-access channel without feedback.

## Depends on

- [Operational capacity region of a two-user discrete memoryless channel](mac-capacity-region.md)
- [Single-letter capacity region of the two-user multiple-access channel](../remaining-clauses-of-two-user-discrete-memoryless-mac-and-ac.md)

## Proof depends on

- [Operational capacity region of a two-user discrete memoryless channel](mac-capacity-region.md)
- [Single-letter capacity region of the two-user multiple-access channel](../remaining-clauses-of-two-user-discrete-memoryless-mac-and-ac.md)
- [Shannon's channel coding theorem, achievability](../shannon-s-channel-coding-theorem/channel-coding-achievability.md)
- [Mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Sources

- T. M. Cover and C. S. K. Leung, "An achievable rate region for the multiple-access channel with feedback", *IEEE Transactions on Information Theory* 27(3) (1981), 292–298, [doi:10.1109/TIT.1981.1056357](https://doi.org/10.1109/TIT.1981.1056357) (main theorem).
- F. M. J. Willems, "The feedback capacity region of a class of discrete memoryless multiple access channels", *IEEE Transactions on Information Theory* 28(1) (1982), 93–95, [doi:10.1109/TIT.1982.1056437](https://doi.org/10.1109/TIT.1982.1056437) (tightness for a class of channels).
