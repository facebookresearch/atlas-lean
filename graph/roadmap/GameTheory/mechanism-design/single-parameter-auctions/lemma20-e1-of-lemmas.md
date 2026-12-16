# Lemma 20, inequality (E1), from Lemmas 21 and 22 as hypotheses

Let `κ > 0`,
`1 < γ̄ < γ ≤ γ*`, `R(γ̄) = R(γ) + ∆` and `0 ≤ ∆ ≤ ∆*`. Let `d`, `D`, `D̄ : ℝ → ℝ` with `d`
nondecreasing on `[1, γ]` and `κ ≤ d(1)`, `D` and `D̄` integrable on `(1, γ]` with
`∫₁^γ D = γ - 1 + q - v q` and `∫₁^γ D̄ = γ - 1 + q̄ - v q̄` for real `v`, `q`, `q̄`. Assume the
tails `0 ≤ ∫_y^γ (D(x) e^{-Q(γ)} - D̄(x) e^{-Q(γ̄)}) dx` for every `y ∈ [1, γ]` (Lemma 21) and
`γ*² ∆* / κ ≤ (γ - 1 + q - v q) - (v - 1)(q - q̄) / (e^{-Q(γ)} / e^{-Q(γ̄)} - 1)` (Lemma 22 at
`p = v`). Then

`∫_{γ̄}^{γ} (e^{-Q(x)} - e^{-Q(γ̄)}) dx ≤ ∫₁^{γ} d(x) (D(x) e^{-Q(γ)} - D̄(x) e^{-Q(γ̄)}) dx`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous pricing*, arXiv:1811.00763v1, §5.5, proof of Lemma 20, inequality (E1). In the paper `D = D_k` and `D̄ = D̄_k` are buyer `k`'s virtual-value CDFs before and after DIMINISH, `d = d_k` is the product of the other buyers' virtual CDFs, the bound on `d` is inequality (7) at the right limit `d_k(1⁺)`, and the two integrals and both inequalities are proved there; here all of them are hypotheses on arbitrary functions, and the endpoint value `d(1)` is used. This is (E1) for one process of one iteration. The paper's reduction of Lemma 20 (the objective of Program (P1) does not decrease) to (E1), and the other processes, are not formalized here.
