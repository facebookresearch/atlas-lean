# Unbiasedness and exact variance

**Unbiasedness and exact variance** (Irwin and Cheeseman 1939, p. 574; derived): for any real
`x₀, d`, any `n ≥ 1`, and any real vector `P : Fin (k + 1) → ℝ` with `P₀ = 0` and `P_k = 1` (no
positivity of `d`, `[0, 1]` bounds on `P`, or monotonicity of `P` is needed for these algebraic
identities), the weighted mean `expect n P (estimator x₀ d n)` equals `spearmanKarber x₀ d P` and
the weighted second central moment `expect n P (fun r => (estimator x₀ d n r - spearmanKarber x₀ d P) ^ 2)`
equals `d ^ 2 * (∑ i, P i * (1 - P i)) / n`. When `d > 0` and `P` is nondecreasing in `[0, 1]`,
these are the expectation and variance of the Spearman–Kärber estimator under independent
binomial(`n`, `Pᵢ`) counts at doses `xᵢ = x₀ + i d`.

## Sources

- Irwin and Cheeseman (1939), p. 574.
