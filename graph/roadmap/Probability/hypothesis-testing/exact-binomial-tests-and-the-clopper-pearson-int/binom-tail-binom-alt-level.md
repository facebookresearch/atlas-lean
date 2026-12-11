# Acceptance probability at the alternative level

For `n` trials, every real `p` and a
level `0 < α < 1` whose cut `q = binomQuantileCut n p α` is at least `1`, the test accepts with
probability exactly `1 - α` at the alternative level: `binomTail n q (binomAltLevel n p α) = 1 - α`.

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.6, Definition 5 and Eq. (1), https://doi.org/10.1093/bioinformatics/btae047.
