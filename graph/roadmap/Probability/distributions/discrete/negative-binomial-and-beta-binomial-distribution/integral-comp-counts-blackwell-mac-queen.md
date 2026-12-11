# Expectations of functions of the counts of a Pólya urn

Let $\alpha > 0$ and let `H` be
a probability measure on $\{0, \dots, m\}$ charging every point. For the Blackwell–MacQueen urn
with parameter `α` and base measure `H` and every real function `g` of count vectors, the
expectation of `g` of the colour counts of the first `n` draws is
$\sum_k g(k)$ `dirichletMultinomialReal n a k`, the sum running over the count vectors `k` with
$\sum_i k_i = n$, where $a_i = \alpha H(\{i\})$.

## Sources

- derived here, from `blackwellMacQueen_singleton` and `card_filter_counts_eq`.
