# Rate-distortion function of a source law

Let $\mathcal A$ and $\hat{\mathcal A}$ be measurable spaces with $\hat{\mathcal A}$ nonempty, let $d : \mathcal A \times \hat{\mathcal A} \to [0, +\infty]$ be measurable (the value $+\infty$ is allowed), and let $X$ be a random element of $\mathcal A$ with law $P_X$. For a Markov kernel $P_{Y \mid X}$ from $\mathcal A$ to $\hat{\mathcal A}$, let $(X, Y)$ have the joint law $P_X P_{Y \mid X}$ on $\mathcal A \times \hat{\mathcal A}$, and let $I(X; Y) \in [0, +\infty]$ be the [mutual information](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md) of that joint law in bits. For a real number $D$, the rate-distortion function of $P_X$ is

$$\varphi_X(D) = \inf\big\{ I(X; Y) : P_{Y \mid X} \text{ a Markov kernel from } \mathcal A \text{ to } \hat{\mathcal A} \text{ with } \mathbb E[d(X, Y)] \le D \big\} \in [0, +\infty],$$

with $\inf \emptyset = +\infty$. It comes with two thresholds in $[0, +\infty]$:

$$D_0 = \inf\{D \in \mathbb R : \varphi_X(D) < +\infty\}, \qquad D_{\max} = \inf_{\hat x \in \hat{\mathcal A}} \mathbb E[d(X, \hat x)],$$

with $\inf \emptyset = +\infty$ in $D_0$. For $D < 0$ no kernel satisfies the constraint, since $d \ge 0$, so $\varphi_X(D) = +\infty$ and $D_0 \ge 0$.

Mutual information in bits, the nonempty reconstruction space $\hat{\mathcal A}$ and the restriction to nonnegative distortion (the source allows values in $\mathbb R \cup \{+\infty\}$, p. 484) are this page's conventions.

## Remarks

The source's claims beyond the statement above. $D_{\max}$ is an infimum over constant reconstructions, which use no information about $X$; when it is attained at some $\hat x$, that constant reconstruction reaches every distortion $D \ge D_{\max}$ at rate zero (Remark 24.4, p. 486).

Another page states a special case: [Finite Rate Distortion](../finite-alphabet-rate-distortion-theory/finite-rate-distortion.md) is this infimum for finite alphabets and finite distortion values.

## Depends on

- [Mutual information of a joint probability measure](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)

## Proof depends on

None.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, authors' draft of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, the distortion metric, p. 484; Theorem 24.3 (the function $\varphi_X$), p. 485; Theorem 24.4(b) and (e) (the thresholds $D_0$ and $D_{\max}$) and Remark 24.4, p. 486. Published by Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351) (not read; unverified).
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Theorem 23.2 (the function $\varphi_X$), p. 243; Theorem 23.3, parts 2 and 4 (the thresholds $D_0$ and $D_{\max}$), and the note after it, p. 243.
