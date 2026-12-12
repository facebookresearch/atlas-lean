# Wyner wiretap channel secrecy capacity

For a degraded wiretap channel, the largest rate at which a message can be sent reliably while keeping the eavesdropper's normalized equivocation at the full message rate is the maximum of I(X;Y) minus I(X;Z).

**Theorem (Wyner, 1975).** Let $p(y \mid x)$ be a discrete memoryless main channel with finite alphabets and let $p(z \mid y)$ be a discrete memoryless channel to the eavesdropper, so that $X - Y - Z$ is a Markov chain (physically degraded wiretap channel). A secrecy rate $R$ is achievable if for every $\varepsilon > 0$ and large $n$ there are codes with $2^{nR}$ equiprobable messages $M$, error probability at the legitimate receiver at most $\varepsilon$, and $\frac1n H(M \mid Z^n) \ge R - \varepsilon$. The supremum of achievable secrecy rates is

$$
C_s = \max_{p(x)} \bigl[I(X; Y) - I(X; Z)\bigr],
$$

and Wyner characterizes the full region of pairs (rate, equivocation rate).

## Expansion

Achievability uses a randomized encoder: generate $2^{n(R + R')}$ codewords with $R' \approx I(X;Z)$, index them by the message and a uniformly random auxiliary index, and transmit the selected codeword. The legitimate receiver decodes both indices when $R + R' < I(X;Y)$; the eavesdropper's channel can resolve essentially all of the auxiliary randomness, so $H(M \mid Z^n) \ge n(R - \varepsilon)$. The converse combines Fano's inequality with $H(M \mid Z^n) - H(M \mid Y^n) \le I(X^n;Y^n \mid Z^n)$ and degradedness, then single-letterizes.

Key unstated prerequisites needed before this node is ready for formalization:

- Equivocation $H(M \mid Z^n)$ as a secrecy measure and its weak-secrecy normalization.
- Stochastic encoding with auxiliary randomization (wiretap coding).
- Fano's inequality and the data processing inequality along $X - Y - Z$.

## Depends on

- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)

## Proof depends on

- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)
- [Fano's inequality](../../../information-inequalities/fano-s-inequality/fano-inequality.md)
- [Data-processing inequality](../../../information-inequalities/data-processing-inequality/measure-mutual-information-comp-le.md)
- [Chain rule for mutual information](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-chain-rule.md)

## Sources

- A. D. Wyner, "The wire-tap channel", *Bell System Technical Journal* 54(8) (1975), 1355–1387, [doi:10.1002/j.1538-7305.1975.tb02040.x](https://doi.org/10.1002/j.1538-7305.1975.tb02040.x) (main theorem on the rate–equivocation region).
