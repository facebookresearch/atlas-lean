# The coefficient sequence of the data `D` in weight `k`

With
`σ(n) = EisensteinSeries.sigmaChar (k - 1) ψ φ n`, the twisted divisor sum
`∑_{d ∣ n} ψ(n/d) φ(d) d^{k-1}` (`k - 1` the truncated subtraction of natural numbers, so the
exponent is `max(k - 1, 0)`), it is `n ↦ σ(n/t)`, zero unless `t ∣ n`, when `e2` is false, and
`n ↦ σ(n) - t σ(n/t)`, the second term zero unless `t ∣ n`, when `e2` is true. For `k ≥ 1`, `σ(n)`
is given by the formula of Stein's (5.3.1) (§5.3, p. 88) for the coefficient of `q^n`, `n ≥ 1`, in
`E_{k,ψ,φ}(q)`. For the data of Stein's basis in weight `k ≥ 2` (see `EisData`), the sequence with
`e2 = false` is that of the dilation `E_{k,ψ,φ}(q^t)`, and the sequence with `e2 = true`, used
there only in weight `2` with `ψ = φ = 1` and `t > 1`, is that of `E_2(q) - t E_2(q^t)`; the
definition does not ask for this.
