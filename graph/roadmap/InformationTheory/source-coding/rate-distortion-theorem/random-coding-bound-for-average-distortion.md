# Random coding bound for average distortion

Let $\mathcal A$ and $\hat{\mathcal A}$ be measurable spaces, let $d : \mathcal A \times \hat{\mathcal A} \to [0, +\infty]$ be measurable, let $P_X$ be a probability measure on $\mathcal A$ and $P_{Y \mid X}$ a Markov kernel from $\mathcal A$ to $\hat{\mathcal A}$, and let $(X, Y)$ be a random pair with joint law $P_{X,Y} = P_X P_{Y \mid X}$ on $\mathcal A \times \hat{\mathcal A}$. Let $i$ be an [information density](../../channel-coding/one-shot-achievability-bounds/information-density.md) of $P_{X,Y}$ to base $2$, with values in $[-\infty, +\infty]$. Fix a reconstruction $y_0 \in \hat{\mathcal A}$ and an integer $M \ge 1$.

Then there are a measurable encoder $f : \mathcal A \to \{1, \dots, M + 1\}$ and a decoder $g : \{1, \dots, M + 1\} \to \hat{\mathcal A}$ such that, with $\hat X = g(f(X))$,

1. $d(X, \hat X) \le d(X, y_0)$ almost surely, and
2. for every real $\gamma > 0$,

    $$\mathbb E[d(X, \hat X)] \le \mathbb E[d(X, Y)] + \mathbb E[d(X, y_0)]\, e^{-M/\gamma} + \mathbb E\big[d(X, y_0)\, 1\{i(X; Y) > \log_2 \gamma\}\big],$$

    where all expectations lie in $[0, +\infty]$, $e$ is the base of the natural logarithm, and $(+\infty) \cdot 0 = 0$ inside the last expectation.

One code serves every $\gamma > 0$. The encoder's measurability, needed for the expectation, is this page's convention.

## Remarks

The source's claims beyond the statement above. The code comes from random coding: $M$ codewords drawn independently from the marginal $P_Y$ of $Y$, together with the fallback codeword $y_0$, and the encoder picks a codeword of least distortion. A version for the probability of excess distortion, without the fallback codeword, bounds $\mathbb P[d(X, \hat X) > D]$ by $e^{-M/\gamma} + \mathbb P[\{d(X, Y) > D\} \cup \{i(X; Y) > \log_2 \gamma\}]$ for a code with $M$ codewords (Theorem 25.3, p. 496).

## Depends on

- [Information density](../../channel-coding/one-shot-achievability-bounds/information-density.md)

## Proof depends on

- [Conditional change of measure for the information density](../../channel-coding/one-shot-achievability-bounds/conditional-change-of-measure-for-the-information-density.md)
- For $\delta \in [0, 1]$, $\gamma > 0$ and an integer $M \ge 1$, $(1 - \delta)^M \le e^{-M/\gamma} + (1 - \gamma \delta)^+$ (Polyanskiy and Wu, (25.12), p. 495).
- Averaging over a random codebook: some codebook does at least as well as the average (Polyanskiy and Wu, proof of Theorem 25.2, pp. 494–495).

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, authors' draft of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, Theorem 25.2, the remarks after it and its proof, pp. 493–495; Theorem 25.3, p. 496. Published by Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351) (not read; unverified).
