# Hamming variational rate

For real $\delta$, $V_H(\delta)$ is the real infimum of
$h(a) - h(b)$ over real $a, b$ with $0 \le b < a \le 1/2$ and

$$1 - 2\delta < \frac{2(a - b)(1 - a - b)}{\sqrt{a(1 - a)}},$$

where $h$ is the binary entropy in bits. Square roots and quotients are Mathlib's total
operations, and a real infimum is $0$ for an empty set or one not bounded below.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, [`ComparatorChallenges/B_BinaryCodes.lean`, lines 29–31 and 55–63](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_BinaryCodes.lean#L29-L63).
