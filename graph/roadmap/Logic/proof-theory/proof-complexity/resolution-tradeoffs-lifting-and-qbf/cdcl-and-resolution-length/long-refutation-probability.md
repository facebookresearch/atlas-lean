# Long Refutation Probability

The proportion of graphs for which every sequence-based resolution refutation has at
least `L` clause lines, including repeated lines and the final empty clause. For `d ≤ n`,
this is the probability under independent uniform neighbourhood choices. When `n < d` and
`0 < m`, the sample space is empty and the assigned value is zero; along a degree schedule
`d(n)` satisfying `d(n) ≤ n` eventually (such as `⌈log₂ m(n)⌉` in
`randomFunctionalPigeonholeResolutionLength`), only finitely many dimensions have `n < d(n)`
and they do not affect the limit.
