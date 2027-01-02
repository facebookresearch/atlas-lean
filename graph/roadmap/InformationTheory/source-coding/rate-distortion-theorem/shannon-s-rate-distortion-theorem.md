# Shannon's rate-distortion theorem

Let $\mathcal A$ and $\hat{\mathcal A}$ be measurable spaces with $\hat{\mathcal A}$ nonempty, let $d : \mathcal A \times \hat{\mathcal A} \to [0, +\infty]$ be measurable (the value $+\infty$ is allowed), and let $S_1, S_2, \dots$ be independent random elements of $\mathcal A$ with common law $P_S$. Let $R(D)$ be the [operational rate-distortion function](lossy-block-codes-and-the-operational-rate-distortion-function.md) of this source for the separable distortion $d(s^n, \hat s^n) = \frac1n \sum_{i=1}^n d(s_i, \hat s_i)$, and let $\varphi_S$, $D_0$ and $D_{\max}$ be the [rate-distortion function of $P_S$ and its thresholds](rate-distortion-function-of-a-source-law.md), with mutual information in bits:

$$\varphi_S(D) = \inf_{P_{\hat S \mid S} :\ \mathbb E[d(S, \hat S)] \le D} I(S; \hat S), \qquad D_0 = \inf\{D : \varphi_S(D) < +\infty\}, \qquad D_{\max} = \inf_{\hat s \in \hat{\mathcal A}} \mathbb E[d(S, \hat s)].$$

Suppose that $D_{\max} < +\infty$ and that $D$ is a real number with $D > D_0$. Then

$$R(D) = \varphi_S(D).$$

In particular, for every real $r > \varphi_S(D)$ there is, for every sufficiently large block length $n$, an $(n, M, D)$-code with $M \le 2^{nr}$.

## Proof sketch

This follows Polyanskiy and Wu (the converse, p. 490, and the proof of Theorem 25.1, pp. 496–497), with the counts made explicit.

Converse: an $(n, M, D)$-code gives $\log_2 M \ge \varphi_{S^n}(D) = n\, \varphi_S(D)$, so $R(D) \ge \varphi_S(D)$.

Achievability: fix $\delta > 0$ with $D - \delta > D_0$, a kernel $P_{\hat S \mid S}$ with $\mathbb E[d(S, \hat S)] \le D - \delta$ and $I = I(S; \hat S) < +\infty$, and a reconstruction $\hat s_0$ with $\mathbb E[d(S, \hat s_0)] < +\infty$, which exists since $D_{\max} < +\infty$ (the infimum need not be attained). For each $n$, apply the random coding bound to $X = S^n$ with the product kernel, the fallback word $y_0 = (\hat s_0, \dots, \hat s_0)$, $M_n = \lceil 2^{n(I + 2\delta)} \rceil$ and $\gamma_n = 2^{n(I + \delta)}$. The code has $M_n + 1$ words, fallback word included, and $\frac1n \log_2 (M_n + 1) \to I + 2\delta$. In the bound, the first term is at most $D - \delta$. The second is at most $\mathbb E[d(S, \hat s_0)]\, e^{-2^{n\delta}}$, since $M_n / \gamma_n \ge 2^{n\delta}$. The third tends to $0$: the information density of $(S^n, \hat S^n)$ is the sum of $n$ independent copies of the single-letter density, which is integrable with mean $I$, so by the law of large numbers the event that it exceeds $n(I + \delta)$ has probability tending to $0$; and $\frac1n \sum_{j=1}^n d(S_j, \hat s_0)$ has expectation at most $\sup\{\mathbb E[d(S, \hat s_0) 1_E] : \mathbb P(E) \le \mathbb P(E_n)\}$ on such an event $E_n$, which tends to $0$. So for all large $n$ the code is an $(n, M_n + 1, D)$-code, and $R(D) \le I + 2\delta$. Taking the infimum over kernels gives $R(D) \le \varphi_S(D - \delta) + 2\delta$, and continuity of $\varphi_S$ on $(D_0, +\infty)$ gives $R(D) \le \varphi_S(D)$ as $\delta \to 0$.

## Remarks

The source's claims beyond the statement above. The hypothesis $D_{\max} < +\infty$ still allows $d$ to take the value $+\infty$; when $D_{\max} = +\infty$ and $d$ is a real-valued metric, every finite codebook has infinite expected distortion, so $R(D) = +\infty$ for every finite $D$ (Remark 25.1, p. 491). The equality can fail at $D = D_0$: for an i.i.d. source on a finite metric space $\mathcal A = \hat{\mathcal A}$ whose law gives every point positive probability and is not uniform, with $d$ the metric, $D_0 = 0$ and $R(0+) < R(0)$, while $\varphi_S$ is right-continuous at $0$, that is, continuous relative to $D \ge 0$ (Remark 25.1, p. 491, with Theorem 24.4(d), p. 486, and Exercise V.5, p. 546). Under mild extra conditions the same limit holds for a different criterion, the probability that the distortion exceeds $D$, in place of the expected distortion bounded above: for achievability the source points out that its proof already controls the distortion with high probability, and for the converse it assumes $\mathbb E[d(S, \hat s)^p] < +\infty$ for some $\hat s$ and some $p > 1$ and converts excess-distortion codes into average-distortion codes (Remark 25.2, p. 497, with Theorem 24.9, p. 488). El Gamal and Kim state the theorem for finite alphabets, in their limit-superior convention, for every $D \ge D_{\min} = \mathbb E[\min_{\hat x} d(X, \hat x)]$, and prove achievability by random codebooks and joint typicality encoding (Lecture 3, pp. 3-40 and 3-43 to 3-47).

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
- [Information density](../../channel-coding/one-shot-achievability-bounds/information-density.md)
- For the product of $n$ copies of a joint law, the information density is the sum of the $n$ single-letter information densities (Polyanskiy and Wu, proof of Theorem 19.8, p. 376, and proof of Theorem 25.1, p. 496).
- The expectation of the information density is well defined and nonnegative, so its negative part has finite expectation, and it equals the mutual information (Polyanskiy and Wu, Proposition 18.2, p. 351); so the single-letter density is integrable when $I(S; \hat S) < +\infty$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, authors' draft of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, Theorem 25.1, (25.3) and (25.4), and Remark 25.1, p. 491; proof of Theorem 25.1, pp. 496–497, with Lemma 25.4, p. 497; the converse, p. 490; Remark 25.2, p. 497, and Theorem 24.9, p. 488. Published by Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351) (not read; unverified).
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Theorem 24.2 and the remarks after it, p. 247; proof of Theorem 24.2, with Lemma 24.1, pp. 251–252.
- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v4 (2010), <https://arxiv.org/pdf/1001.3404v4>, Lecture 3: lossy source coding theorem, p. 3-40; proof of achievability, pp. 3-43 to 3-47; proof of the converse, p. 3-48 (finite alphabets).
- C. E. Shannon, Coding theorems for a discrete source with a fidelity criterion, *IRE National Convention Record*, Part 4 (1959), 142–163 (not read; unverified); Polyanskiy and Wu (p. 490) and El Gamal and Kim (p. 3-40) name it as the origin of the theorem.
