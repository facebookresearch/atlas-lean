# Scalar AWGN converse on input laws

For noise variance `N > 0`, every input law `p` in the
feasible set at budget `P` gives at most `ofReal (log (1 + P / N) / (2 log 2))` bits through the
scalar AWGN channel: the all-law bound `measureMutualInformation_scalarAWGN_le` of
`MathlibExt.InformationTheory.AWGNConverse`, read on the canonical realization of `p`.
