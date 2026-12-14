# Length of an arithmetic codeword

The arithmetic codeword of a block of probability $q > 0$ has at least $\log_2(1/q)$ and at most $\lceil \log_2(1/q) \rceil + 1$ bits.

Let $\mathcal{X}$ be a finite alphabet with a [strict total order](../../../Order/ordered-sets/strict-total-orders/strict-total-order.md), let $n \ge 1$ be an integer, order the blocks $x^n \in \mathcal{X}^n$ by the [lexicographic order](lexicographic-order-on-blocks.md), and let $Q_{X^n}$ be a [probability distribution](../../../Probability/not-yet-classified/is-dist.md) on $\mathcal{X}^n$. Then for every block $x^n \in \mathcal{X}^n$ with $Q_{X^n}(x^n) > 0$, the length $\ell(f(x^n))$ of its [arithmetic codeword](arithmetic-code.md) $f(x^n)$ satisfies

$$
\log_2 \frac{1}{Q_{X^n}(x^n)} \le \ell(f(x^n)) \le \left\lceil \log_2 \frac{1}{Q_{X^n}(x^n)} \right\rceil + 1.
$$

The page assumes that the alphabet $\mathcal{X}$ is finite and that its ordering is a strict total order.

## Remarks

The lecture notes state the upper bound and add "(This is an exercise.)" (Section 9.1, p. 102). The book's display (13.2) (Section 13.1, p. 246 of the copy read) states both inequalities above, and its Exercise II.13(c) (p. 268 of the copy read) asks for a proof when $Q_{X^n}$ is the product of $n$ copies of a distribution on the alphabet. The page adds the assumptions that the alphabet is finite and that its ordering is a strict total order, as on [Cumulative probability of a block](cumulative-probability-of-a-block.md).

## Depends on

- [Arithmetic code](arithmetic-code.md)
- [Lexicographic order on blocks](lexicographic-order-on-blocks.md)
- [Probability distributions on a finite set](../../../Probability/not-yet-classified/is-dist.md)
- [Strict total order](../../../Order/ordered-sets/strict-total-orders/strict-total-order.md)

## Proof depends on

- [The fixed-width encoding has the stated length](../../../ComputerScience/algebraic-and-numerical-algorithms/fixed-width-binary-encodings/length-to-bits-be.md)

## Expansion

Both sources leave the proof as an exercise. A good expansion adds pages, on settled sources, for its two steps and lists them under `## Proof depends on`: for the upper bound, that every half-open interval of length $q > 0$ contains a dyadic interval of length $2^{-K}$ with $K = \lceil \log_2(1/q) \rceil + 1$; for the lower bound, that a dyadic interval $[m 2^{-k}, (m+1) 2^{-k})$ contained in a half-open interval $[a, a + q)$ has $a \le m 2^{-k}$ and $(m+1) 2^{-k} \le a + q$, hence $2^{-k} \le q$. The Mathlib theorem `Set.Ico_subset_Ico_iff` states the first part of the lower-bound step: in a linear order, if $a_1 < b_1$, then $[a_1, b_1) \subseteq [a_2, b_2)$ if and only if $a_2 \le a_1$ and $b_1 \le b_2$. The declaration `MathlibExt.InformationTheory.ArithmeticCoding.arithCode_interval_subset` proves the upper-bound step when $q$ and $c$ are the mass and the cumulative mass of a symbol under a probability assignment with positive rational values on a finite linearly ordered set: the codeword $w$ of length $K$ that this declaration's code assigns to the symbol satisfies $c \le 0.w$ and $0.w + 2^{-K} \le c + q$, where $0.w$ is the binary fraction with the digits of $w$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 13.1, p. 246 (display (13.2)), and Exercise II.13(c), p. 268.
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 9.1, p. 102 (the upper bound).
