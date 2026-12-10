# Validity of the binomial quantile test

Let `μ` be a probability measure, let `α ≤ 1`,
let `0 ≤ p ≤ p' ≤ 1` and let `n ≤ m`. If `X` has the binomial law `Bin(m, p')` under `μ`, then
`X` is less than the cut `q = binomQuantileCut n p α` with probability at most `1 - α`:

$$\mu\{\omega : X(\omega) < q\} \le 1 - \alpha.$$

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Sections 2.3 and 2.4 (Algorithms 1 and 2), https://doi.org/10.1093/bioinformatics/btae047.
