# Rate function

`r(q) = inf_{k ≥ 1} -(1/k) log P(S_k ≥ q k)` (equation (7)), used for
`q ≤ 1`, of either sign, with `P(S_k ≥ q k)` read as `P.real` of the set of outcomes where
`S_k ≥ q k`. For i.i.d. letters from a countable alphabet with measurable singletons, under a
probability measure, these sets are events, and every probability in it is at least
`P(A₁ = B₁) ^ k > 0`: when all `k` letter pairs `(A_i, B_i)` agree, `S_k = k ≥ q k`. For `q > 1`
and `μ, δ ≥ 0` they vanish (`S_k ≤ k`), and `Real.log 0 = 0` makes `rate` `0` there instead of the
source's `∞`.
