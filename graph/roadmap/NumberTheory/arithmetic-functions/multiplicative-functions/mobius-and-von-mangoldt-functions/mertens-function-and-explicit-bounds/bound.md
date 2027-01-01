# A floor-function approximation bound for the Mertens function

Let `p` and `q` be lists
of positive integers with at most `1103` entries each and `|slope p - slope q| ≤ 10⁻⁵`, and let
`r(n) = 1 + ∑_{a ∈ p} ⌊n / a⌋ - ∑_{b ∈ q} ⌊n / b⌋` (`res p q`). For every real `x ≥ 0` and every
natural number `N`, the Mertens function `M(x) = ∑_{1 ≤ k ≤ x} μ(k)` (`mertensSum`) satisfies
`|M(x)| ≤ 1103 + (10⁻⁵ + 1104 / (N + 1)) x + (1 + |r(N)|) / 2 + ∑_{i < N} cost p q x i`, where
`cost p q x i = x |r(i + 1)| / (i + 1)² + |r(i + 1) - r(i)| / 2`.
