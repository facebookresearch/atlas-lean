# Convexity and continuity of the rate-distortion function

Let $\mathcal A$ and $\hat{\mathcal A}$ be measurable spaces with $\hat{\mathcal A}$ nonempty, let $d : \mathcal A \times \hat{\mathcal A} \to [0, +\infty]$ be measurable, let $X$ be a random element of $\mathcal A$ with law $P_X$, and let $\varphi_X : \mathbb R \to [0, +\infty]$, $D_0$ and $D_{\max}$ be the [rate-distortion function of $P_X$ and its thresholds](rate-distortion-function-of-a-source-law.md), with mutual information in bits. Then:

1. $\varphi_X$ is nonincreasing: $\varphi_X(D_1) \ge \varphi_X(D_2)$ whenever $D_1 \le D_2$.
2. $\varphi_X$ is convex: for all real $D_1, D_2$ and $t \in [0, 1]$,

    $$\varphi_X\big(t D_1 + (1 - t) D_2\big) \le t\, \varphi_X(D_1) + (1 - t)\, \varphi_X(D_2),$$

    computed in $[0, +\infty]$ with $0 \cdot (+\infty) = 0$.
3. $\varphi_X$ is finite and continuous on the open interval $(D_0, +\infty)$, which is empty when $D_0 = +\infty$.
4. $\varphi_X(D) = 0$ for every $D > D_{\max}$.

The restriction to nonnegative distortion is this page's (the source allows values in $\mathbb R \cup \{+\infty\}$, p. 484).

## Depends on

- [Rate-distortion function of a source law](rate-distortion-function-of-a-source-law.md)

## Proof depends on

- Convexity of mutual information in the channel for a fixed input law (Polyanskiy and Wu, Theorem 5.3, p. 92).
- A convex function finite on an open interval is continuous there.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, authors' draft of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, the distortion metric, p. 484; Theorem 24.4(a), (b) and (e), first claim, with its proof, p. 486; Theorem 5.3, p. 92. Published by Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351) (not read; unverified).
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Theorem 23.3, parts 1, 2 and 4 (first claim), with its proof, pp. 243–244.
