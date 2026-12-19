# Shannon's rate-distortion theorem

Let $\mathcal A$ and $\hat{\mathcal A}$ be measurable spaces with $\hat{\mathcal A}$ nonempty, let $d : \mathcal A \times \hat{\mathcal A} \to [0, +\infty]$ be measurable (the value $+\infty$ is allowed), and let $S_1, S_2, \dots$ be independent random elements of $\mathcal A$ with common law $P_S$. Let $R(D)$ be the [operational rate-distortion function](lossy-block-codes-and-the-operational-rate-distortion-function.md) of this source for the separable distortion $d(s^n, \hat s^n) = \frac1n \sum_{i=1}^n d(s_i, \hat s_i)$, and let $\varphi_S$, $D_0$ and $D_{\max}$ be the [rate-distortion function of $P_S$ and its thresholds](rate-distortion-function-of-a-source-law.md), with mutual information in bits:

$$\varphi_S(D) = \inf_{P_{\hat S \mid S} :\ \mathbb E[d(S, \hat S)] \le D} I(S; \hat S), \qquad D_0 = \inf\{D : \varphi_S(D) < +\infty\}, \qquad D_{\max} = \inf_{\hat s \in \hat{\mathcal A}} \mathbb E[d(S, \hat s)].$$

Suppose that $D_{\max} < +\infty$ and that $D$ is a real number with $D > D_0$. Then

$$R(D) = \varphi_S(D).$$

In particular, for every real $r > \varphi_S(D)$ there is, for every sufficiently large block length $n$, an $(n, M, D)$-code with $M \le 2^{nr}$.

## Remarks

The source's claims beyond the statement above. The hypothesis $D_{\max} < +\infty$ still allows $d$ to take the value $+\infty$; when $D_{\max} = +\infty$ and $d$ is a real-valued metric, every finite codebook has infinite expected distortion, so $R(D) = +\infty$ for every finite $D$ (Remark 25.1, p. 491). The equality can fail at $D = D_0$: for an i.i.d. source on a finite metric space with a non-uniform law and $d$ the metric, $D_0 = 0$ and $R(0+) < R(0)$, while $\varphi_S$ is continuous at $0$ (Remark 25.1, p. 491, with Theorem 24.4(d), p. 486, and Exercise V.5, p. 546). The theorem also holds for the probability of excess distortion under mild extra conditions: the achievability proof already works with high probability, and the converse follows when $\mathbb E[d(S, \hat s)^p] < +\infty$ for some $\hat s$ and some $p > 1$, by converting excess-distortion codes into average-distortion codes (Remark 25.2, p. 497, with Theorem 24.9, p. 488). El Gamal and Kim state the theorem for finite alphabets, in their limit-superior convention, for every $D \ge D_{\min} = \mathbb E[\min_{\hat x} d(X, \hat x)]$, and prove achievability by random codebooks and joint typicality encoding (Lecture 3, pp. 3-40 and 3-43 to 3-47).

Another page states a finite-block bound at the distortion floor for a full-support source: [At the distortion floor a full-support source needs a separate message for every word](../../not-yet-classified/part-02/operational-distortion-floor.md).

## Depends on

- [Lossy block codes and the operational rate-distortion function](lossy-block-codes-and-the-operational-rate-distortion-function.md)
- [Rate-distortion function of a source law](rate-distortion-function-of-a-source-law.md)

## Proof depends on

- [Converse bound for lossy compression](converse-bound-for-lossy-compression.md)
- [Single-letterization of the rate-distortion function](single-letterization-of-the-rate-distortion-function.md)
- [Convexity and continuity of the rate-distortion function](convexity-and-continuity-of-the-rate-distortion-function.md)
- [Random coding bound for average distortion](random-coding-bound-for-average-distortion.md)
- [Law of large numbers, almost sure and $L^1$](../../../Probability/laws-of-large-numbers/classical-inequalities-and-limit-theorems/lln-ae-and-l1.md)
- [Lower integral on sets of small measure](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/small-set-integral.md)
- The information density of a product of $n$ copies of a joint law is the sum of the $n$ single-letter information densities, and its mean is the mutual information (Polyanskiy and Wu, Proposition 18.2, p. 351, and proof of Theorem 25.1, p. 496).

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, authors' draft of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, Theorem 25.1, (25.3) and (25.4), and Remark 25.1, p. 491; proof of Theorem 25.1, pp. 496–497, with Lemma 25.4, p. 497; the converse, p. 490; Remark 25.2, p. 497, and Theorem 24.9, p. 488. Published by Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351) (not read; unverified).
- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v4 (2010), <https://arxiv.org/pdf/1001.3404v4>, Lecture 3: lossy source coding theorem, p. 3-40; proof of achievability, pp. 3-43 to 3-47; proof of the converse, p. 3-48 (finite alphabets).
- C. E. Shannon, Coding theorems for a discrete source with a fidelity criterion, *IRE National Convention Record*, Part 4 (1959), 142–163 (not read; unverified); Polyanskiy and Wu (p. 490) and El Gamal and Kim (p. 3-40) name it as the origin of the theorem.
