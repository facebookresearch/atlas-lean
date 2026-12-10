# Existence and priceability of Method of Equal Shares outputs

For finite candidates
and a finite, nonempty electorate, approval ballots `A` (possibly empty), and `1 ≤ k ≤ |C|`,
MES starts with no selected candidates and budget `k / |V|` per voter. Each candidate costs one.
A candidate outside the selected set is affordable exactly when its supporters' remaining
budgets sum to at least one. Its price is the least nonnegative `ρ` for which their capped
payments `min (b i) ρ` sum to one. Each round chooses an affordable candidate with minimum
price, adds it, and subtracts these payments from its supporters' budgets. Any minimizing
tie choice is allowed. The rule stops exactly when no unselected candidate is affordable.

A terminal output exists, and every such output has at most `k` members and is priceable
in the sense that `priceableCommittee` specifies: there are a common price `p > 0` and
nonnegative payments from voters to approved candidates such that each voter spends at most
one, each member receives `p`, each non-member receives zero, and the approving voters of each
non-member have combined remaining budget at most `p`. In particular, empty ballots give the
empty output. The nonempty-electorate assumption makes the initial budget division valid.
The voter types, ballots, and committee sets follow `resoluteApprovalCommittee`; MES may
return fewer than `k` candidates.

## Sources

- D. Peters and P. Skowron, *Proportionality and the Limits of Welfarism*, EC 2020, arXiv:1911.11747 (Rule X and priceability); D. Peters, G. Pierczyński and P. Skowron, *Proportional Participatory Budgeting with Additive Utilities*, NeurIPS 2021, arXiv:2008.13276 (Method of Equal Shares).
