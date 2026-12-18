# Binary entropy in bits

For real $t$, $h(t) = -t \log_2 t - (1 - t) \log_2 (1 - t)$,
computed as Mathlib's binary entropy divided by $\log 2$. Mathlib's total logarithm gives
$h(0) = h(1) = 0$ and defines $h$ at every real $t$.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, [`ComparatorChallenges/B_BinaryCodes.lean`, lines 25–27](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_BinaryCodes.lean#L25-L27).
