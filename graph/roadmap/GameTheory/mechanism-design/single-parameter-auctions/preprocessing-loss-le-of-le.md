# Preprocessing loss for any family below the dilated CDFs

Let `0 < ε < 1` and for each
`i ∈ s` let `D i, Ds i : ℝ → ℝ` be monotone `[0, 1]`-valued functions satisfying `Ds i x ≤ D i
((1 + ε) * x)` on `(1, Rinv ε]`, with integrable tails `1 - D i` on `(2, ∞)` and `(Rinv ε, ∞)`
whose respective integrals are bounded above by `a i` and nonnegative `b i`, with
`∑ i ∈ s, log (1 + a i) ≤ R 2` and `∑ i ∈ s, log (1 + b i) ≤ ε`. The bound at `2` implies
`0 ≤ a i` for each `i ∈ s`. Then `(∫ x in Ioi 1, (1 - ∏ i ∈ s, D i x)) -
∫ x in Ioc 1 (Rinv ε), (1 - ∏ i ∈ s, Ds i x) ≤ 5 * ε`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.1, Algorithm 1, and §5.2, near-optimality (Lemmas 14–15); this one-sided comparison form is derived here from `preprocessing_loss_le`.
