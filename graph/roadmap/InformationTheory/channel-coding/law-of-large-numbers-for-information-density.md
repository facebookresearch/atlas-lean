# Law of large numbers for information density

Let a discrete memoryless channel $P_{Y \mid X}$ have finite alphabets, let $P_X$ be a law on its input alphabet, let
$(X_1, Y_1), (X_2, Y_2), \dots$ be independent pairs, each with joint law $P_X(x) P_{Y \mid X}(y \mid x)$, let $P_Y$ be the
output marginal of this law, and write $X^n = (X_1, \dots, X_n)$ and $Y^n = (Y_1, \dots, Y_n)$. With the [information density](one-shot-achievability-bounds/information-density.md)
$i(x^n; y^n) = \sum_{j=1}^n \log_2 \frac{P_{Y \mid X}(y_j \mid x_j)}{P_Y(y_j)}$, defined on the support of the joint law,
$\frac1n i(X^n; Y^n) \to I(X;Y)$ in probability as $n \to \infty$, where $I(X;Y)$ is the mutual information in bits of the
law $P_X(x) P_{Y \mid X}(y \mid x)$.

## Related topics

- [Weak converse for discrete memoryless channels](shannon-s-channel-coding-theorem/channel-coding-weak-converse.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025 (author draft),
  Definition 18.1, Proposition 18.2 and the proof of Theorem 19.8. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
