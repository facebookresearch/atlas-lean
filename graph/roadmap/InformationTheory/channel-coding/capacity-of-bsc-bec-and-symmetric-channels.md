# Maximum mutual information of weakly symmetric channels

Let $W$ be a channel from a finite nonempty input alphabet $\mathcal{X}$ to a finite output alphabet $\mathcal{Y}$: a
probability law $W(\cdot \mid x)$ on $\mathcal{Y}$ for each input $x$. Suppose that, for some input $x_0$, every row is a
permutation of the row at $x_0$ (for each $x$ there is a bijection $\sigma_x$ of $\mathcal{Y}$ with
$W(y \mid x) = W(\sigma_x^{-1}(y) \mid x_0)$ for all $y$) and that all column sums $\sum_{x} W(y \mid x)$ are equal. Then for
every input law $p$ on $\mathcal{X}$, the [mutual information](../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
$I(X; Y)$ in bits of the joint law $p(x)\, W(y \mid x)$ satisfies

$$I(X; Y) \le \log_2 \lvert \mathcal{Y} \rvert - H\bigl(W(\cdot \mid x_0)\bigr),$$

where $H$ is the Shannon entropy in bits, with equality when $p$ is the uniform law on $\mathcal{X}$.

## Related topics

- [Weak converse for discrete memoryless channels](shannon-s-channel-coding-theorem/channel-coding-weak-converse.md)
- [Shannon's channel coding theorem, achievability](shannon-s-channel-coding-theorem/channel-coding-achievability.md)

## Sources

- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, §7.2, Theorem 7.2.1 (weakly
  symmetric channels).
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025 (author draft),
  Section 19.3 (BSC: $C = \log 2 - h(\delta)$; BEC: $C = 1 - \delta$ bits). <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
