# Cover–El Gamal capacity theorems for the relay channel

For the relay channel, decode-and-forward achieves capacity when the relay channel is physically degraded, compress-and-forward gives another achievable rate, and the cut-set bound is an upper bound.

**Theorem (Cover–El Gamal, 1979).** Let $p(y, y_1 \mid x, x_1)$ be a discrete memoryless relay channel with finite alphabets: the sender transmits $X_i$ as a function of the message, the relay observes $Y_{1i}$ and transmits $X_{1i} = f_i(Y_{11}, \ldots, Y_{1,i-1})$, a function of its strictly past observations, and the receiver observes $Y_i$. Rates are in bits per channel use and $C$ is the capacity. Then:

1. (Cut-set bound) $C \le \max_{p(x, x_1)} \min\{I(X, X_1; Y),\ I(X; Y, Y_1 \mid X_1)\}$.
2. (Decode-and-forward) Every rate below $\max_{p(x, x_1)} \min\{I(X, X_1; Y),\ I(X; Y_1 \mid X_1)\}$ is achievable, and this equals $C$ if the channel is physically degraded, $p(y, y_1 \mid x, x_1) = p(y_1 \mid x, x_1)\,p(y \mid y_1, x_1)$.
3. (Compress-and-forward) Every rate below $I(X; \hat Y_1, Y \mid X_1)$ is achievable for any law $p(x)p(x_1)p(\hat y_1 \mid y_1, x_1)$ with $\hat Y_1$ on a finite alphabet satisfying $I(X_1; Y) \ge I(Y_1; \hat Y_1 \mid X_1, Y)$.

## Expansion

Decode-and-forward uses block Markov superposition coding: in each block the relay decodes the sender's new message and, in the next block, cooperates coherently with the sender to resolve the receiver's uncertainty, decoded by backward or sliding-window decoding. Compress-and-forward has the relay quantize $Y_1$ with Wyner–Ziv binning against the receiver's side information $Y$. The cut-set bound follows from Fano's inequality applied across the two cuts separating the sender from the receiver.

Key unstated prerequisites needed before this node is ready for formalization:

- Block Markov coding and sliding-window or backward decoding.
- Wyner–Ziv compression with decoder side information.
- Fano's inequality and the chain rule for the cut-set bound.

## Depends on

- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Cut-set outer bound for discrete memoryless networks](cut-set-bound-for-networks.md)
- [Wyner–Ziv rate-distortion with decoder side information](../../../source-coding/multiterminal-source-coding/wyner-ziv-side-information.md)
- [Fano's inequality](../../../information-inequalities/fano-s-inequality/fano-inequality.md)
- [Covering lemma](../../../source-coding/covering-lemma.md)

## Sources

- T. M. Cover and A. El Gamal, "Capacity theorems for the relay channel", *IEEE Transactions on Information Theory* 25(5) (1979), 572–584, [doi:10.1109/TIT.1979.1056084](https://doi.org/10.1109/TIT.1979.1056084) (capacity of the degraded relay channel, the upper bound and the compress-and-forward theorem).
