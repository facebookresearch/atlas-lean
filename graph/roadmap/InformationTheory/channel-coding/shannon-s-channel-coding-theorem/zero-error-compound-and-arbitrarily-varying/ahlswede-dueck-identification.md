# Ahlswede–Dueck identification via channels

If the receiver only needs to decide whether a particular message was sent, a discrete memoryless channel can identify doubly exponentially many messages in the blocklength, with double-logarithmic rate equal to the Shannon capacity.

**Theorem (Ahlswede–Dueck, 1989).** Let $W$ be a discrete memoryless channel with finite alphabets and capacity $C > 0$ (in bits). An $(n, N, \lambda_1, \lambda_2)$ identification code consists of probability distributions $Q_1, \ldots, Q_N$ on $\mathcal{X}^n$ and decoding sets $D_1, \ldots, D_N \subseteq \mathcal{Y}^n$ (which may overlap) such that

$$
Q_i W^n(D_i^c) \le \lambda_1 \ \text{ for every } i \in [N], \qquad Q_j W^n(D_i) \le \lambda_2 \ \text{ for all } i, j \in [N] \text{ with } i \ne j,
$$

where $Q W^n(D) = \sum_{x^n} Q(x^n) W^n(D \mid x^n)$. Let $\lambda_1, \lambda_2 > 0$ with $\lambda_1 + \lambda_2 < 1$, and let $N(n, \lambda_1, \lambda_2)$ be the largest $N$ for which such a code exists (it is finite under this condition). Then

$$
\lim_{n \to \infty} \frac1n \log_2 \log_2 N(n, \lambda_1, \lambda_2) = C .
$$

The lower bound $\liminf \ge C$ and a converse for sufficiently small $\lambda_1, \lambda_2$ are due to Ahlswede and Dueck; the upper bound for every $\lambda_1 + \lambda_2 < 1$ is due to Han and Verdú. The quantity $\frac1n \log_2 \log_2 N$ is a double-logarithmic rate: $N$ grows like $2^{2^{n(C + o(1))}}$; it is unrelated to second-order (dispersion) expansions.

## Expansion

Achievability: use a transmission code of rate close to $C$ to send a short random tag; a family of $2^{2^{n(C - \varepsilon)}}$ subsets of the tag space with small pairwise intersections (a constant-weight code with large distance) defines the identification code, where $Q_i$ is uniform on the codewords in the $i$-th subset and $D_i$ is the union of their decoding sets. Converse (Han–Verdú): by channel resolvability, the output distribution $Q_i W^n$ of each input law is approximated in total variation by the output distribution of a law uniform on a multiset of about $2^{n(C + \varepsilon)}$ input sequences; when $\lambda_1 + \lambda_2 < 1$, distinct identities must have distinct approximations, which bounds $N$ by a double exponential.

Key unstated prerequisites needed before this node is ready for formalization:

- Identification codes with randomized encoding and overlapping decoding sets.
- Constant-weight codes with small pairwise intersections.
- Channel resolvability: approximation of output statistics by finitely supported inputs.

## Depends on

- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)

## Proof depends on

- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Strong converse for discrete memoryless channels](../channel-coding-strong-converse.md)
- [Type class](../../../entropy-and-mutual-information/method-of-types/type-class.md)

## Sources

- R. Ahlswede and G. Dueck, "Identification via channels", *IEEE Transactions on Information Theory* 35(1) (1989), 15–29, [doi:10.1109/18.42172](https://doi.org/10.1109/18.42172) (the identification coding theorem: achievability and the converse for small error probabilities).
- T. S. Han and S. Verdú, "New results in the theory of identification via channels", *IEEE Transactions on Information Theory* 38(1) (1992), 14–25, [doi:10.1109/18.108245](https://doi.org/10.1109/18.108245) (the strong converse for all $\lambda_1 + \lambda_2 < 1$).
- T. S. Han and S. Verdú, "Approximation theory of output statistics", *IEEE Transactions on Information Theory* 39(3) (1993), 752–772, [doi:10.1109/18.256486](https://doi.org/10.1109/18.256486) (channel resolvability used in the converse).
