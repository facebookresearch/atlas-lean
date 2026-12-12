# `O(log² k)` approximation of the impedance

**`O(log² k)` approximation of the impedance** (Yi, Shan, Wang, Paré and Johansson,
Theorem 2, for a balanced-cut step with an `a log k` guarantee). Let `w : V → V → ℝ` be
nonnegative, let `0 ≤ a`, and let `T` be a split tree with disjoint `1/3`-balanced splits
(`|B| ≤ 3 |L|`, `|B| ≤ 3 |R|`) and bag `A` with `k` nodes in which every split of a bag `B` into
`L` and `R` has `cutIn w B R ≤ a * log k * minBisection w B`. Then the crusade
`crusadeOf T.order` from `A` to `∅` has width `z` with
`δ(A) ≤ z ≤ (1 + a / log (3/2) * (log k) ^ 2) * δ(A)`.
