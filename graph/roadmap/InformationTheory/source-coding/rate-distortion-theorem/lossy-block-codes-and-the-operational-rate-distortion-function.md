# Lossy block codes and the operational rate-distortion function

Let $\mathcal A$ and $\hat{\mathcal A}$ be measurable spaces, let $d : \mathcal A \times \hat{\mathcal A} \to [0, +\infty]$ be a measurable distortion measure (the value $+\infty$ is allowed), and let $S_1, S_2, \dots$ be random elements of $\mathcal A$ on one probability space (a source; they need not be independent or identically distributed). For $n \ge 1$, write $S^n = (S_1, \dots, S_n)$ and extend $d$ to blocks by the separable distortion

$$d(s^n, \hat s^n) = \frac{1}{n} \sum_{i=1}^{n} d(s_i, \hat s_i), \qquad s^n \in \mathcal A^n, \ \hat s^n \in \hat{\mathcal A}^n.$$

For integers $n \ge 1$ and $M \ge 1$ and a real number $D$, an $(n, M, D)$-code is a pair of a measurable encoder $f : \mathcal A^n \to \{1, \dots, M\}$ and a decoder $g : \{1, \dots, M\} \to \hat{\mathcal A}^n$ whose expected distortion satisfies

$$\mathbb E\big[d\big(S^n, g(f(S^n))\big)\big] \le D,$$

the expectation of a $[0, +\infty]$-valued random variable. The least code size and the operational rate-distortion function are

$$M^*(n, D) = \min\{M \ge 1 : \text{an } (n, M, D)\text{-code exists}\} \in \{1, 2, \dots\} \cup \{+\infty\}, \qquad R(D) = \limsup_{n \to \infty} \frac{1}{n} \log_2 M^*(n, D) \in [0, +\infty],$$

with $\min \emptyset = +\infty$ and $\log_2(+\infty) = +\infty$. For $D < 0$ no code exists, since the distortion is nonnegative, so $M^*(n, D) = +\infty$ for every $n$ and $R(D) = +\infty$.

The encoder's measurability (so that the expectation is defined), the restriction to nonnegative distortion (the source allows values in $\mathbb R \cup \{+\infty\}$, p. 484), the conventions $\min \emptyset = +\infty$ and $\log_2(+\infty) = +\infty$, and the base 2 of the logarithm are this page's conventions.

## Remarks

For an i.i.d. source, joining codes of lengths $m$ and $n$ multiplies their message counts and weights their expected distortions by $m/(m+n)$ and $n/(m+n)$. If both meet budget $D$, the combined code also meets it. Thus $\log_2 M^*(n,D)$ is subadditive. Polyanskiy and Wu give the resulting block-rate limit as the infimum of the normalized log sizes (remark after Definition 24.2, p. 485, referring to Exercise V.2). For a finite source alphabet, with code size counted by the distinct reconstructions, [Concatenating lossy block codes gives a limit for their optimal fixed-budget rate](../../not-yet-classified/part-02/lossy-code-concatenation.md) states this limit. El Gamal and Kim use a different convention for finite alphabets: a pair $(R, D)$ is achievable if some sequence of codes with indices in $[1 : 2^{nR})$ at block length $n$ has expected distortion with limit superior at most $D$, and their rate-distortion function is the infimum of the achievable rates $R$ (Lecture 3, pp. 3-38 and 3-39).

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, authors' draft of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, the distortion metric, p. 484; Section 24.2: separable distortion (24.8), Definition 24.2, (24.9) and (24.10), and the remark after it, p. 485. Published by Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351) (not read; unverified).
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 23.2: the distortion metric, p. 242; Definition 23.1 (separable distortion, $(n, M, D)$-codes, $M^*(n, D)$ and $R(D)$), pp. 242–243.
- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v4 (2010), <https://arxiv.org/pdf/1001.3404v4>, Lecture 3, pp. 3-37 to 3-39 (distortion measure, average per-letter distortion, rate-distortion codes, achievable pairs and the rate-distortion function, for finite alphabets).
