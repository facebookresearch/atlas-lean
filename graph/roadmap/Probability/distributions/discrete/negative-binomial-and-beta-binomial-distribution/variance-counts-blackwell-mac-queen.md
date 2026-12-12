# Variance of the counts of a Pólya urn

Let $\alpha > 0$ and let `H` be a probability
measure on $\{0, \dots, m\}$ charging every point. For the Blackwell–MacQueen urn with parameter
`α` and base measure `H`, the number of draws of colour `i` among the first `n` has variance
$n p (1 - p) (n + \alpha) / (1 + \alpha)$ with $p = H(\{i\})$.

## Sources

- derived here, from `integral_comp_counts_blackwellMacQueen` and `sum_sq_sub_dirichletMultinomialReal`.
