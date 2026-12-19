# Converse bound for lossy compression

Let $\mathcal A$ and $\hat{\mathcal A}$ be measurable spaces with $\hat{\mathcal A}$ nonempty, let $d : \mathcal A \times \hat{\mathcal A} \to [0, +\infty]$ be measurable, let $X$ be a random element of $\mathcal A$ with law $P_X$, and let $\varphi_X$ be the [rate-distortion function of $P_X$](rate-distortion-function-of-a-source-law.md), with mutual information in bits. Let $M \ge 1$ be an integer and $D$ a real number, and let $W$, with values in $\{1, \dots, M\}$, and $\hat X$, with values in $\hat{\mathcal A}$, be random variables on the same probability space as $X$ forming a Markov chain $X \to W \to \hat X$ (given $W$, $\hat X$ is conditionally independent of $X$), with

$$\mathbb E[d(X, \hat X)] \le D.$$

Then

$$\log_2 M \ge \varphi_X(D).$$

In particular, no such $W$ and $\hat X$ exist when $\varphi_X(D) = +\infty$, for instance when $D < 0$. Applied to a block $X = S^n$ of a source with the separable distortion, every [$(n, M, D)$-code](lossy-block-codes-and-the-operational-rate-distortion-function.md) satisfies $\log_2 M \ge \varphi_{S^n}(D)$, where $\varphi_{S^n}$ is the rate-distortion function of the law of $S^n$ on $\mathcal A^n$; hence $\log_2 M^*(n, D) \ge \varphi_{S^n}(D)$.

The restriction to nonnegative distortion is this page's (the source allows values in $\mathbb R \cup \{+\infty\}$, p. 484).

## Depends on

- [Rate-distortion function of a source law](rate-distortion-function-of-a-source-law.md)
- [Lossy block codes and the operational rate-distortion function](lossy-block-codes-and-the-operational-rate-distortion-function.md)

## Proof depends on

- [Data-processing inequality](../../information-inequalities/data-processing-inequality/measure-mutual-information-comp-le.md)
- The mutual information between $X$ and a random variable $W$ with at most $M$ values is at most $H(W) \le \log_2 M$ (Polyanskiy and Wu, proof of Theorem 24.3, p. 486).

## Remarks

Another page states the finite-alphabet case together with the convexity of the rate-distortion function: [Converse for lossy source coding](../converse-for-lossy-source-coding.md).

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, authors' draft of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, the distortion metric, p. 484; Theorem 24.3 and its proof, pp. 485–486; the special case $X = S^n$, giving $\log M^*(n, D) \ge \varphi_{S^n}(D)$, p. 490. Published by Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351) (not read; unverified).
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Theorem 23.2 and its proof, p. 243.
