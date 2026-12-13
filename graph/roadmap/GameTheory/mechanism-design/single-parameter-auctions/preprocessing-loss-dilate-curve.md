# Preprocessing loss for the actual dilated curves

Let `0 < ε < 1`, and for each `i ∈ s`
let `rr i` be concave on `[0, 1]` with `rr i 1 ≥ 0` and `virtualQuantile (rr i) (1 + ε) < 1` (no
continuity hypothesis on `rr i` is needed). Assume the virtual tails `1 - virtualCDF (rr i)` are
integrable on `(2, ∞)` and `(Rinv ε, ∞)` with their respective integrals bounded above by
`a i` and nonnegative `b i`, with `∑ i ∈ s, log (1 + a i) ≤ R 2` and
`∑ i ∈ s, log (1 + b i) ≤ ε`. The bound at `2` implies `0 ≤ a i` for each `i ∈ s`.
Then the original objective on `(1, ∞)` minus the truncated dilated objective on `(1, Rinv ε]`
is at most `5 * ε`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.1, Algorithm 1, and §5.2, near-optimality (Lemmas 14–15); this curve-level corollary is derived here from `preprocessing_loss_le_of_le`.
