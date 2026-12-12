# Alternative level of the binomial quantile test

For `n` trials, success probability `p`
and level `α`, with `q = binomQuantileCut n p α`, `binomAltLevel n p α` is the Clopper–Pearson
lower endpoint `clopperPearsonLower n q (2 * (1 - α))`, that is
`inf {p' ∈ [0, 1] | 1 - α ≤ binomTail n q p'}` (with `inf ∅ = 0`).

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.6, Definition 5 and Eq. (1) (with `p = A ^ k`), https://doi.org/10.1093/bioinformatics/btae047.
