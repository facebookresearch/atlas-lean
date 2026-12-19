# Conditioning the history law on an information set

With valid sender rows and a message
`m` whose information set meets the support of the history law, as `PMF.filter` requires,
`PMF.filter` of the history law on the information set of `m` gives the normalized Bayes update at
each history `(t, m)` of the set. That condition says exactly that `m` has positive probability
(`exists_mem_support_historyLaw`, `not_exists_mem_support_historyLaw`).
