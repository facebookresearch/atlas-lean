# Probability of a sequence of draws from a Pólya urn

Let $\alpha > 0$ and let `H` be a
probability measure on $\{0, \dots, m\}$ charging every point. For the Blackwell–MacQueen urn with
parameter `α` and base measure `H`, the first `n` draws equal a given sequence `s` with probability
`dirichletMarginal a c`, which is
$\Gamma(\alpha)/\Gamma(\alpha + n) \cdot \prod_i \Gamma(a_i + c_i)/\Gamma(a_i)$, where
$a_i = \alpha H(\{i\})$ and $c_i$ is the number of draws of colour `i` in `s`.

## Sources

- derived here, from `blackwellMacQueen_succ_pi` and `dirichletMarginal_add_indicator`.
