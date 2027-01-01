/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Distributions.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import MathlibExt.Probability.Distributions.BetaMeasurable
import MathlibExt.Probability.Distributions.BetaMoments

/-!
# The moment `E[X log X]` of the beta law with integer shapes

For natural shapes `l, m > 0`, a random variable `X ~ Beta(l, m)` (Mathlib's `betaMeasure l m`)
has `E[X log X] = l / (l + m) · (H_l - H_{l+m})`, where `H_n` is the `n`-th harmonic number
`harmonic n`. Hart and Martínez compute this moment in the proof of their Theorem 2.

The source integrates `x ^ s (1 - x) ^ t log x` by parts repeatedly, with the primitive
`A_s(x) = x ^ (s + 1) log x / (s + 1) - x ^ (s + 1) / (s + 1) ^ 2` of `x ^ s log x`. Here the
primitive only gives `∫₀¹ xⁿ log x dx = -1 / (n + 1) ^ 2`, which settles the shapes `(l, 1)`.
The other integer shapes follow by induction on `m` from the one-step mixture identity
`E_{α,β}[g(X)] = α / (α + β) · E_{α+1,β}[g(X)] + β / (α + β) · E_{α,β+1}[g(X)]` for shapes
`α, β > 0` and `g` integrable against `Beta(α, β)`. It comes from `1 = x + (1 - x)` and the density
identity `betaPDFReal_mul_pow`. Integrability is needed, since the integral of a function that is
not integrable is `0` by convention: for `g(x) = 1 / x` and `α = β = 1` the left side is `0` and the
right side is `1 / 2 · 2 + 1 / 2 · 0 = 1`.

The source's `A_s(0) = 0` is a limit. In Lean, `Real.log 0 = 0` makes `x ↦ x ^ (s + 1) log x`
continuous on `[0, 1]` with value `0` at `0`, and the beta law gives the endpoints no mass.

## Main results

* `integral_pow_mul_log_zero_one`: `∫₀¹ xⁿ log x dx = -1 / (n + 1) ^ 2` for natural `n`.
* `ProbabilityTheory.integral_pow_mul_one_sub_pow_mul_betaMeasure`:
  `E_{α,β}[X ^ k (1 - X) ^ m g(X)] = B(α + k, β + m) / B(α, β) · E_{α+k,β+m}[g(X)]`.
* `ProbabilityTheory.integral_betaMeasure_eq_mix`: the one-step mixture identity above, for
  `α, β > 0` and `g` integrable against `Beta(α, β)`.
* `ProbabilityTheory.integrable_mul_log_betaMeasure`: `x log x` is integrable against
  `Beta(α, β)` for `α, β > 0`.
* `ProbabilityTheory.integral_mul_log_betaMeasure_natCast`: the moment formula.

## References

* [A. Hart and S. Martínez, *An entropy-based technique for classifying bacterial chromosomes
  according to synonymous codon usage* (proof of Theorem 2, pp. 7–8)][hart2015entropy]
-/

@[expose] public section

open MeasureTheory

/-- For natural `n`, `∫₀¹ xⁿ log x dx = -1 / (n + 1) ^ 2`; at `n = 0` this is
`∫₀¹ log x dx = -1`.

Source: [A. Hart and S. Martínez, *An entropy-based technique for classifying bacterial
chromosomes according to synonymous codon usage* (proof of Theorem 2, p. 7)][hart2015entropy],
the value `θ(s, 0) = -1 / (s + 1) ^ 2`. -/
theorem integral_pow_mul_log_zero_one (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ n * Real.log x = -1 / ((n : ℝ) + 1) ^ 2 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  -- The source's primitive `A_n`, written so that its continuity at `0` is visible.
  let A : ℝ → ℝ := fun y => y ^ n * (y * Real.log y) / (n + 1) - y ^ (n + 1) / (n + 1) ^ 2
  have hcont : ContinuousOn A (Set.Icc 0 1) :=
    (((continuous_pow n).mul Real.continuous_mul_log).div_const _ |>.sub
      ((continuous_pow (n + 1)).div_const _)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (x ^ n * Real.log x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h := (((hasDerivAt_pow (n + 1) x).mul (Real.hasDerivAt_log hx0)).div_const
      ((n : ℝ) + 1)).sub ((hasDerivAt_pow (n + 1) x).div_const (((n : ℝ) + 1) ^ 2))
    have hA : A = fun y => y ^ (n + 1) * Real.log y / (n + 1) - y ^ (n + 1) / (n + 1) ^ 2 := by
      funext y
      simp only [A]
      ring
    rw [hA]
    convert h using 1
    push_cast
    field_simp
    ring
  have hint : IntervalIntegrable (fun x : ℝ => x ^ n * Real.log x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul (continuous_pow n).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  simp only [A, one_pow, Real.log_one, mul_zero, zero_div, zero_sub, ne_eq,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, sub_zero]
  ring

namespace ProbabilityTheory

/-- **Tilting the beta law.** For `α, β > 0`, natural `k, m` and every `g : ℝ → ℝ`,
`E_{α,β}[X ^ k (1 - X) ^ m g(X)] = B(α + k, β + m) / B(α, β) · E_{α+k,β+m}[g(X)]`, where
`E_{α,β}` integrates against `Beta(α, β)` and `B = beta`. No integrability hypothesis is
needed.

Source: derived here from `betaPDFReal_mul_pow`; for `g = 1` it recovers
`integral_pow_mul_one_sub_pow_betaMeasure`. -/
theorem integral_pow_mul_one_sub_pow_mul_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (k m : ℕ) (g : ℝ → ℝ) :
    ∫ x, x ^ k * (1 - x) ^ m * g x ∂betaMeasure α β =
      beta (α + k) (β + m) / beta α β * ∫ x, g x ∂betaMeasure (α + k) (β + m) := by
  rw [integral_betaMeasure hα hβ, integral_betaMeasure (by positivity) (by positivity),
    ← integral_const_mul]
  congr 1 with x
  rw [← mul_assoc, betaPDFReal_mul_pow hα hβ k m x, mul_assoc]

/-- **One-step mixture identity for the beta law.** For `α, β > 0` and `g` integrable against
`Beta(α, β)`,
`E_{α,β}[g(X)] = α / (α + β) · E_{α+1,β}[g(X)] + β / (α + β) · E_{α,β+1}[g(X)]`, where
`E_{α,β}` integrates against `Beta(α, β)`.

Source: derived here, by splitting `g(x) = x g(x) + (1 - x) g(x)` and tilting each term
(`integral_pow_mul_one_sub_pow_mul_betaMeasure`). -/
theorem integral_betaMeasure_eq_mix {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {g : ℝ → ℝ}
    (hg : Integrable g (betaMeasure α β)) :
    ∫ x, g x ∂betaMeasure α β =
      α / (α + β) * ∫ x, g x ∂betaMeasure (α + 1) β +
        β / (α + β) * ∫ x, g x ∂betaMeasure α (β + 1) := by
  have hmem := ae_mem_Ioo_betaMeasure α β
  have h1 : Integrable (fun x => x * g x) (betaMeasure α β) := by
    refine hg.mono (measurable_id.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    filter_upwards [hmem] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2.le
  have h2 : Integrable (fun x => (1 - x) * g x) (betaMeasure α β) := by
    refine hg.mono
      ((measurable_const.sub measurable_id).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    filter_upwards [hmem] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hx.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hx.1])
  have e1 := integral_pow_mul_one_sub_pow_mul_betaMeasure hα hβ 1 0 g
  have e2 := integral_pow_mul_one_sub_pow_mul_betaMeasure hα hβ 0 1 g
  simp only [pow_one, pow_zero, mul_one, one_mul, Nat.cast_one, Nat.cast_zero, add_zero] at e1 e2
  calc ∫ x, g x ∂betaMeasure α β
      = ∫ x, (x * g x + (1 - x) * g x) ∂betaMeasure α β := by
        congr 1 with x
        ring
    _ = ∫ x, x * g x ∂betaMeasure α β + ∫ x, (1 - x) * g x ∂betaMeasure α β :=
        integral_add h1 h2
    _ = _ := by
        rw [e1, e2, beta_add_one_left hα hβ, beta_comm α (β + 1), beta_add_one_left hβ hα,
          beta_comm β α, add_comm β α]
        have := (beta_pos hα hβ).ne'
        field_simp

/-- For `α, β > 0`, `x ↦ x log x` is integrable against `Beta(α, β)`.

Source: derived here: the law is carried by `(0, 1)`, where `|x log x| < 1`. -/
theorem integrable_mul_log_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun x => x * Real.log x) (betaMeasure α β) := by
  have := isProbabilityMeasureBeta hα hβ
  refine (integrable_const (1 : ℝ)).mono Real.continuous_mul_log.aestronglyMeasurable ?_
  filter_upwards [ae_mem_Ioo_betaMeasure α β] with x hx
  rw [norm_one, Real.norm_eq_abs, mul_comm]
  exact (Real.abs_log_mul_self_lt x hx.1 hx.2.le).le

/-- `E[X log X] = -l / (l + 1) ^ 2` for `X ~ Beta(l, 1)`, whose density is `l x ^ (l - 1)`
on `(0, 1)`. -/
private lemma integral_mul_log_betaMeasure_one {l : ℕ} (hl : 0 < l) :
    ∫ x, x * Real.log x ∂betaMeasure l 1 = -((l : ℝ) / ((l : ℝ) + 1) ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have hα : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hB : beta ((n + 1 : ℕ) : ℝ) 1 = 1 / ((n : ℝ) + 1) := by
    rw [beta, Real.Gamma_one, Nat.cast_succ,
      Real.Gamma_add_one (s := (n : ℝ) + 1) (by positivity)]
    have := (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < n + 1)).ne'
    field_simp
  rw [integral_betaMeasure hα one_pos]
  have hzero : ∀ x ∉ Set.Ioo (0 : ℝ) 1,
      betaPDFReal ((n + 1 : ℕ) : ℝ) 1 x * (x * Real.log x) = 0 := by
    intro x hx
    rw [betaPDFReal, ite_eq_right (show ¬(0 < x ∧ x < 1) from hx), zero_mul]
  have hon : Set.EqOn (fun x => betaPDFReal ((n + 1 : ℕ) : ℝ) 1 x * (x * Real.log x))
      (fun x => ((n : ℝ) + 1) * (x ^ (n + 1) * Real.log x)) (Set.Ioo 0 1) := by
    intro x hx
    simp only
    rw [betaPDFReal, ite_eq_left (show 0 < x ∧ x < 1 from hx), hB, sub_self, Real.rpow_zero,
      Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast]
    field_simp
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    setIntegral_congr_fun measurableSet_Ioo hon, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow_mul_log_zero_one]
  push_cast
  field_simp

/-- The closed form `l / (l + m) · (H_l - H_{l+m})` satisfies the one-step mixture identity of
`integral_betaMeasure_eq_mix` in the shapes. -/
private lemma logMomentFormula_mix {l m : ℕ} (hl : 0 < l) (hm : 0 < m) :
    (l : ℝ) / (l + m) * ((harmonic l : ℝ) - harmonic (l + m)) =
      l / (l + m) * (((l + 1 : ℕ) : ℝ) / (((l + 1 : ℕ) : ℝ) + m) *
          ((harmonic (l + 1) : ℝ) - harmonic (l + 1 + m))) +
        m / (l + m) * (l / (l + ((m + 1 : ℕ) : ℝ)) *
          ((harmonic l : ℝ) - harmonic (l + (m + 1)))) := by
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [show l + 1 + m = l + m + 1 by omega, show l + (m + 1) = l + m + 1 by omega,
    harmonic_succ l, harmonic_succ (l + m)]
  push_cast
  have h1 : (l : ℝ) + m ≠ 0 := by positivity
  have h2 : (l : ℝ) + 1 + m ≠ 0 := by positivity
  have h3 : (l : ℝ) + (m + 1) ≠ 0 := by positivity
  have h4 : (l : ℝ) + m + 1 ≠ 0 := by positivity
  have h5 : (l : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **The moment `E[X log X]` of the beta law with integer shapes.** For natural `l, m > 0`,
`E[X log X] = l / (l + m) · (H_l - H_{l+m})` for `X ~ Beta(l, m)`, where `H_n = harmonic n` is
the `n`-th harmonic number.

Source: [A. Hart and S. Martínez, *An entropy-based technique for classifying bacterial
chromosomes according to synonymous codon usage* (proof of Theorem 2, pp. 7–8)][hart2015entropy],
stated there for `(W, 1 - W) ~ Dirichlet(l, m)`, that is `W ~ Beta(l, m)`, as
`E(W log W) = -l / (l + m) (ξ_{l+m} - ξ_l)` with `ξ_n` the `n`-th harmonic number. -/
theorem integral_mul_log_betaMeasure_natCast {l m : ℕ} (hl : 0 < l) (hm : 0 < m) :
    ∫ x, x * Real.log x ∂betaMeasure l m =
      l / (l + m) * ((harmonic l : ℝ) - harmonic (l + m)) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction m generalizing l with
  | zero =>
    rw [zero_add, Nat.cast_one, integral_mul_log_betaMeasure_one hl, harmonic_succ]
    push_cast
    have : (l : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  | succ m ih =>
    have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    have hm' : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hrec := integral_betaMeasure_eq_mix hl' hm' (integrable_mul_log_betaMeasure hl' hm')
    rw [ih hl, ← Nat.cast_add_one l, ih (Nat.succ_pos l), ← Nat.cast_add_one (m + 1)] at hrec
    exact mul_left_cancel₀ (by positivity)
      (add_left_cancel (hrec.symm.trans (logMomentFormula_mix hl (Nat.succ_pos m))))

end ProbabilityTheory
