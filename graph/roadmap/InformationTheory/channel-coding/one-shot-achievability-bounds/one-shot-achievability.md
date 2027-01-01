# One-shot achievability (Shannon/Feinstein/DT bounds)

This node collects one-shot achievability bounds for a channel $P_{Y \mid X}$ with input law $P_X$, joint law $P_{X,Y}$ and
the [information density](information-density.md) $i$ of $P_{X,Y}$ with respect to a [σ-finite](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md) measure $\mu$ with $P_{X,Y} \ll \mu$ and
$P_X P_Y \ll \mu$, with values in $[-\infty, +\infty]$ as in the source's Definition 18.1. When moreover $P_{X,Y} \ll P_X P_Y$,
$i(x;y) = \log \frac{dP_{X,Y}}{d(P_X \times P_Y)}(x, y)$ for $P_{X,Y}$-almost every $(x, y)$.

## Depends on

- [Information density](information-density.md)
- [σ-finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Code with $M$ messages and average error probability at most $\varepsilon$](m-epsilon-code.md)
- [Code with $M$ messages and maximal error probability at most $\varepsilon$](m-epsilon-max-code.md)

## Proof depends on

- [Shannon's achievability bound](shannon-s-achievability-bound.md)
- [Dependence-testing bound](dependence-testing-bound.md)
- [Tails of the information density](tails-of-the-information-density.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Expansion

A sound expansion has separate pages for:

1. **Shannon's bound.** For every $M \ge 1$ and $\gamma > 0$ there is a code with $M$ messages and average error at most
   $\Pr[i(X;Y) \le \log M + \gamma] + e^{-\gamma}$ (with natural logarithms), as stated in the source.
2. **Feinstein's lemma.** For every $\gamma > 0$ and every $\varepsilon \in (0, 1)$ there is a code with
   $M \ge \gamma(\varepsilon - \Pr[i(X;Y) < \log \gamma])$ messages and maximal error at most $\varepsilon$, as stated in the source.
3. **Dependence-testing bound.** Average error at most
   $\mathbb{E}\bigl[\exp\bigl(-\bigl(i(X;Y) - \log\frac{M-1}{2}\bigr)^+\bigr)\bigr]$, as stated in the source.

Each bound is a separate page with its exact message and error conventions.

Items 1 and 3 have their pages, [Shannon's achievability bound](shannon-s-achievability-bound.md) and the [dependence-testing bound](dependence-testing-bound.md), the latter for $M \ge 2$. Item 2 has no page yet. Its page states the book's Theorem 18.7 (p. 357 of the copy read) and lists under `## Proof depends on` pages for the steps of the printed proof (book, pp. 358–359; lecture notes, Theorem 15.3 and its proof, pp. 158–159): the greedy choice of codewords $c_1, c_2, \dots$ with decoding regions $D_j = E_{c_j} \setminus \bigcup_{l < j} D_l$, where $E_x = \{y : i(x; y) \ge \log \gamma\}$ and $P_{Y \mid X}(D_j \mid c_j) \ge 1 - \varepsilon$, including a choice that does not stop; and the bound (18.13), $P_Y(E_x) \le 1/\gamma$ for $P_X$-almost every $x$, for the non-strict event, beside the [tails of the information density](tails-of-the-information-density.md) for the strict one.

The following are leads. Polyanskiy, Poor and Verdú state Feinstein's bound as their Theorem 1, $M \ge \beta(\epsilon - \mathbb P[i(X; Y) \le \log \beta])$ (p. 5 of the copy read), and derive it from their Theorem 21, proved by sequential random coding with $M$ codewords chosen one at a time (pp. 19–20), with the bound $\mathbb P[i(x; Y) \ge \log \gamma] \le 1/\gamma$, (92) (p. 20); their Theorem 24 gives $M \ge 1 + \gamma(\epsilon P_X[\mathsf F] - \mathbb P[i(X; Y) < \log \gamma])$ for codewords in a set $\mathsf F$ (p. 22). Feinstein (1954) proves his theorem for finite alphabets and sequences of independent symbols, with a maximal family of codewords and disjoint decoding sets (Section II, the Theorem, p. 6, and its proof, pp. 6–7 of the scan read).

## Related topics

- [Weak converse for discrete memoryless channels](../shannon-s-channel-coding-theorem/channel-coding-weak-converse.md)
- [Cross-entropy is entropy plus divergence](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/cross-entropy-eq-shannon-entropy-add-kl.md)

## Sources

- Information Theory: From Coding to Learning — Yury Polyanskiy (MIT) and Yihong Wu (Yale); Cambridge University Press 2025; authors' draft, Definition 18.1, Thm 18.5 (Shannon), Thm 18.6 (DT bound), Thm 18.7 (Feinstein). <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>: Section 15.4, Theorem 15.3 and its proof, pp. 158–159.
- Y. Polyanskiy, H. V. Poor and S. Verdú, Channel coding rate in the finite blocklength regime, *IEEE Transactions on Information Theory* 56(5) (2010) 2307–2359, [doi:10.1109/TIT.2010.2043769](https://doi.org/10.1109/TIT.2010.2043769); read in the authors' copy dated 14 October 2010, <https://people.lids.mit.edu/yp/homepage/data/finite_block.pdf>, with its page numbers: Section II-A, Theorem 1, p. 5; Section III-D, Theorems 21, 23 and 24, pp. 19–22.
- A. Feinstein, A new basic theorem of information theory, *Transactions of the IRE Professional Group on Information Theory* 4(4) (1954) 2–22, [doi:10.1109/TIT.1954.1057459](https://doi.org/10.1109/TIT.1954.1057459); read in the Internet Archive scan of the issue, <https://archive.org/details/ieee-transactions-on-information-theory_1954-09_pgit-4>: Section II, the Theorem, p. 6, and its proof, pp. 6–7.
