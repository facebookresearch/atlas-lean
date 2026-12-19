# Single-letterization of the rate-distortion function

Let $\mathcal A$ and $\hat{\mathcal A}$ be measurable spaces with $\hat{\mathcal A}$ nonempty, let $d : \mathcal A \times \hat{\mathcal A} \to [0, +\infty]$ be measurable, let $n \ge 1$, and let $S_1, \dots, S_n$ be independent random elements of $\mathcal A$ with common law $P_S$. Write $\varphi_S$ for the [rate-distortion function](rate-distortion-function-of-a-source-law.md) of $P_S$ with distortion $d$, and $\varphi_{S^n}$ for the rate-distortion function of the law of $S^n = (S_1, \dots, S_n)$ on $\mathcal A^n$, with reconstructions in $\hat{\mathcal A}^n$ and the separable distortion

$$d(s^n, \hat s^n) = \frac{1}{n} \sum_{i=1}^{n} d(s_i, \hat s_i),$$

both with mutual information in bits. Then for every real number $D$,

$$\varphi_{S^n}(D) = n\, \varphi_S(D),$$

with $n \cdot (+\infty) = +\infty$.

The restriction to nonnegative distortion is this page's (the source allows values in $\mathbb R \cup \{+\infty\}$, p. 484).

## Depends on

- [Rate-distortion function of a source law](rate-distortion-function-of-a-source-law.md)

## Proof depends on

- [Convexity and continuity of the rate-distortion function](convexity-and-continuity-of-the-rate-distortion-function.md)
- For independent $S_1, \dots, S_n$ and any $\hat S^n$, $I(S^n; \hat S^n) \ge \sum_{i=1}^n I(S_i; \hat S^n) \ge \sum_{i=1}^n I(S_i; \hat S_i)$ (Polyanskiy and Wu, Theorem 6.1(b), (6.2), p. 106, with the [data-processing inequality](../../information-inequalities/data-processing-inequality/measure-mutual-information-comp-le.md)).
- The product of $n$ copies of a kernel $P_{\hat S \mid S}$ gives $I(S^n; \hat S^n) = n\, I(S; \hat S)$ and separable distortion $\mathbb E[d(S, \hat S)]$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, authors' draft of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, the distortion metric, p. 484; Theorem 24.8 and its proof, pp. 487–488; Theorem 6.1(b), (6.2), p. 106. Published by Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351) (not read; unverified).
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Theorem 24.1 and its proof (the product channel gives $\varphi_{S^n}(D) \le n \varphi_S(D)$, and the converse chain gives $\varphi_{S^n}(D) \ge n \varphi_S(D)$), pp. 246–247.
