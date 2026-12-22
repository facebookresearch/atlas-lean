/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The root in `(0, 1)` of `-log x = Λ (c - x)`

For real numbers `Λ` and `c`, the log–affine gap is `h(x) = -log x - Λ (c - x)`. It is strictly
convex on `(0, ∞)` and tends to `+∞` as `x → 0⁺`, and `h(1) = -Λ (c - 1)`. For `Λ > 0` and
`c > 1` it therefore has exactly one zero `x*` in `(0, 1]`, which lies in `(0, 1)`, with `h > 0`
on `(0, x*)` and `h < 0` on `(x*, 1]`: a point `x ∈ (0, 1]` with `h(x) ≤ 0` satisfies `x ≥ x*`.
At every `x < c` the gap decreases strictly in `Λ`, so for `c > 1` the root `x*` decreases
strictly in `Λ` on `(0, ∞)`.

With `c = 1 + ι`, `x` the surviving fraction `S_f / S_0` of susceptibles and `ι = I_0 / S_0`,
an epidemic final-size inequality `-log x ≤ Λ (1 + ι - x)` reads `h(x) ≤ 0`, and these facts
turn it into the lower bound `x ≥ x*`.

## Main definitions

* `Real.logAffineGap Λ c x`: the gap `-log x - Λ (c - x)`.
* `Real.logAffineRoot Λ c`: the infimum of the `x ∈ (0, 1]` with `logAffineGap Λ c x ≤ 0`.

## Main results

* `Real.strictConvexOn_logAffineGap`: for all `Λ` and `c`, the gap is strictly convex on
  `(0, ∞)`.
* `Real.tendsto_logAffineGap_nhdsGT_zero`: for all `Λ` and `c`, it tends to `+∞` as `x → 0⁺`.
* `Real.logAffineGap_one`: `h(1) = -Λ (c - 1)`.
* `Real.logAffineRoot_mem_Ioo`, `Real.logAffineGap_logAffineRoot`: for `Λ > 0` and `c > 1`,
  `x* ∈ (0, 1)` and `h(x*) = 0`.
* `Real.existsUnique_logAffineGap_eq_zero`, `Real.eq_logAffineRoot_of_logAffineGap_eq_zero`:
  for `Λ > 0` and `c > 1`, `x*` is the only zero of `h` in `(0, 1]`.
* `Real.logAffineGap_pos_of_lt_logAffineRoot`, `Real.logAffineGap_neg_of_logAffineRoot_lt`:
  for `Λ > 0` and `c > 1`, `h > 0` on `(0, x*)` and `h < 0` on `(x*, 1]`.
* `Real.logAffineRoot_le_of_logAffineGap_nonpos`: for `Λ > 0` and `c > 1`, every `x ∈ (0, 1]`
  with `h(x) ≤ 0` satisfies `x* ≤ x`.
* `Real.logAffineGap_lt_logAffineGap_of_lt`: for `Λ₁ < Λ₂` and `x < c`, the gap with `Λ₂` at
  `x` is smaller than the gap with `Λ₁`.
* `Real.strictAntiOn_logAffineRoot`: for `c > 1`, `Λ ↦ x*` is strictly decreasing on `(0, ∞)`.

## References

* S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
  information-based vaccination decision*, arXiv:2404.00365v1 (2024),
  Section 4.1: the final-size estimate (4.12), rewritten after it with `x = S_f / S_0` and
  `Λ = β (1 - ρ_0) S_0 / k` as (4.13). Published as *Mathematics* 14 (2025), 162,
  doi:10.3390/math14010162.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Real

/-- **Log–affine gap.** For real numbers `Λ`, `c` and `x`,
`logAffineGap Λ c x = -log x - Λ (c - x)`. Lean's logarithm takes `log x = log |x|` and
`log 0 = 0`, so the gap is meant for `x > 0`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the final-size
estimate (4.12) with `x = S_f / S_0` and `Λ = β (1 - ρ_0) S_0 / k`, as after (4.12). -/
noncomputable def logAffineGap (Λ c x : ℝ) : ℝ := -log x - Λ * (c - x)

/-- **Root of the log–affine gap in `(0, 1]`.** `logAffineRoot Λ c` is the infimum of the set
of `x ∈ (0, 1]` with `logAffineGap Λ c x ≤ 0`. Lean's infimum of an empty set of reals is `0`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the root `x*` of
`ln x / (x - 1) = Λ` after (4.13), the case `c = 1`. -/
noncomputable def logAffineRoot (Λ c : ℝ) : ℝ :=
  sInf {x ∈ Ioc (0 : ℝ) 1 | logAffineGap Λ c x ≤ 0}

private theorem continuousOn_logAffineGap (Λ c : ℝ) :
    ContinuousOn (logAffineGap Λ c) (Ioi 0) := by
  have hlog : ContinuousOn log (Ioi (0 : ℝ)) :=
    continuousOn_log.mono fun x hx => (mem_Ioi.1 hx).ne'
  exact hlog.neg.sub (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))

/-- **Value of the log–affine gap at `1`.** For all real numbers `Λ` and `c`,
`logAffineGap Λ c 1 = -Λ (c - 1)`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the final-size
estimate (4.12) with `x = S_f / S_0`; at `x = 1` no susceptible is infected. -/
theorem logAffineGap_one (Λ c : ℝ) : logAffineGap Λ c 1 = -(Λ * (c - 1)) := by
  simp [logAffineGap]

/-- **Strict convexity of the log–affine gap.** For all real numbers `Λ` and `c`,
`x ↦ logAffineGap Λ c x = -log x - Λ (c - x)` is strictly convex on `(0, ∞)`: the sum of the
strictly convex `-log` and an affine function.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the analysis of the
final-size inequality after (4.13). -/
theorem strictConvexOn_logAffineGap (Λ c : ℝ) :
    StrictConvexOn ℝ (Ioi 0) (logAffineGap Λ c) := by
  have h1 : StrictConvexOn ℝ (Ioi 0) fun x : ℝ => -log x := strictConcaveOn_log_Ioi.neg
  have h2 : ConvexOn ℝ (Ioi 0) fun x : ℝ => -(Λ * (c - x)) := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    linear_combination (Λ * c) * hab
  convert h1.add_convexOn h2 using 1
  ext x
  simp only [logAffineGap, Pi.add_apply]
  ring

/-- **Blow-up of the log–affine gap at `0`.** For all real numbers `Λ` and `c`,
`logAffineGap Λ c x → +∞` as `x → 0⁺`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the analysis of the
final-size inequality after (4.13). -/
theorem tendsto_logAffineGap_nhdsGT_zero (Λ c : ℝ) :
    Tendsto (logAffineGap Λ c) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun x : ℝ => -log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have h2 : Tendsto (fun x : ℝ => -(Λ * (c - x))) (𝓝[>] 0) (𝓝 (-(Λ * (c - 0)))) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).neg.tendsto 0).mono_left
      nhdsWithin_le_nhds
  convert h1.atTop_add h2 using 1
  ext x
  simp only [logAffineGap]
  ring

private theorem exists_logAffineGap_eq_zero {Λ c : ℝ} (hΛ : 0 < Λ) (hc : 1 < c) :
    ∃ x ∈ Ioo (0 : ℝ) 1, logAffineGap Λ c x = 0 := by
  have hε0 : 0 < exp (-(Λ * c + 1)) := exp_pos _
  have hε1 : exp (-(Λ * c + 1)) < 1 := exp_lt_one_iff.2 (by nlinarith)
  have hgε : 0 < logAffineGap Λ c (exp (-(Λ * c + 1))) := by
    simp only [logAffineGap, log_exp]
    nlinarith [mul_pos hΛ hε0]
  have hg1 : logAffineGap Λ c 1 < 0 := by
    rw [logAffineGap_one]
    nlinarith
  have hcont : ContinuousOn (logAffineGap Λ c) (Icc (exp (-(Λ * c + 1))) 1) :=
    (continuousOn_logAffineGap Λ c).mono fun x hx => lt_of_lt_of_le hε0 hx.1
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hε1.le hcont ⟨hg1.le, hgε.le⟩
  refine ⟨x, ⟨hε0.trans_le hx.1, lt_of_le_of_ne hx.2 ?_⟩, hx0⟩
  rintro rfl
  linarith

-- A zero `x₀ ∈ (0, 1)` splits `(0, 1]` by sign: by strict convexity, `h` lies strictly below the
-- larger of its values at the ends of any open segment.
private theorem sign_of_zero {Λ c x₀ : ℝ} (hΛ : 0 < Λ) (hc : 1 < c) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (h0 : logAffineGap Λ c x₀ = 0) :
    (∀ x, 0 < x → x < x₀ → 0 < logAffineGap Λ c x) ∧
      ∀ x, x₀ < x → x ≤ 1 → logAffineGap Λ c x < 0 := by
  have hconv := strictConvexOn_logAffineGap Λ c
  have hg1 : logAffineGap Λ c 1 < 0 := by
    rw [logAffineGap_one]
    nlinarith
  have h1 : (1 : ℝ) ∈ Ioi 0 := mem_Ioi.2 one_pos
  refine ⟨fun x hx hxx₀ => ?_, fun x hxx₀ hx1 => ?_⟩
  · by_contra hle
    replace hle := not_lt.1 hle
    have hseg : x₀ ∈ openSegment ℝ x 1 := by
      rw [openSegment_eq_Ioo (hxx₀.trans hx₀.2)]
      exact ⟨hxx₀, hx₀.2⟩
    have := hconv.lt_on_openSegment (mem_Ioi.2 hx) h1 (hxx₀.trans hx₀.2).ne hseg
    rw [h0] at this
    exact absurd this (not_lt.2 (max_le hle hg1.le))
  · rcases hx1.eq_or_lt with rfl | hx1
    · exact hg1
    · have hseg : x ∈ openSegment ℝ x₀ 1 := by
        rw [openSegment_eq_Ioo hx₀.2]
        exact ⟨hxx₀, hx1⟩
      have := hconv.lt_on_openSegment (mem_Ioi.2 hx₀.1) h1 hx₀.2.ne hseg
      rw [h0] at this
      exact this.trans_le (max_le le_rfl hg1.le)

private theorem logAffineRoot_eq_of_zero {Λ c x₀ : ℝ} (hΛ : 0 < Λ) (hc : 1 < c)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (h0 : logAffineGap Λ c x₀ = 0) : logAffineRoot Λ c = x₀ := by
  obtain ⟨hpos, hneg⟩ := sign_of_zero hΛ hc hx₀ h0
  have hset : {x ∈ Ioc (0 : ℝ) 1 | logAffineGap Λ c x ≤ 0} = Icc x₀ 1 := by
    ext x
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hg⟩
      refine ⟨not_lt.1 fun hlt => ?_, hx1⟩
      exact absurd hg (not_le.2 (hpos x hx0 hlt))
    · rintro ⟨hx0, hx1⟩
      refine ⟨⟨hx₀.1.trans_le hx0, hx1⟩, ?_⟩
      rcases hx0.eq_or_lt with rfl | hlt
      · exact h0.le
      · exact (hneg x hlt hx1).le
  rw [logAffineRoot, hset, csInf_Icc hx₀.2.le]

/-- **The root of the log–affine gap lies in `(0, 1)`.** For real numbers `Λ > 0` and `c > 1`,
`0 < logAffineRoot Λ c < 1`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the root
`x* ∈ (0, 1)` after (4.13). -/
theorem logAffineRoot_mem_Ioo {Λ c : ℝ} (hΛ : 0 < Λ) (hc : 1 < c) :
    logAffineRoot Λ c ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨x₀, hx₀, h0⟩ := exists_logAffineGap_eq_zero hΛ hc
  rw [logAffineRoot_eq_of_zero hΛ hc hx₀ h0]
  exact hx₀

/-- **The root of the log–affine gap is a zero.** For real numbers `Λ > 0` and `c > 1`,
`logAffineGap Λ c (logAffineRoot Λ c) = 0`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the root `x*` after
(4.13). -/
theorem logAffineGap_logAffineRoot {Λ c : ℝ} (hΛ : 0 < Λ) (hc : 1 < c) :
    logAffineGap Λ c (logAffineRoot Λ c) = 0 := by
  obtain ⟨x₀, hx₀, h0⟩ := exists_logAffineGap_eq_zero hΛ hc
  rw [logAffineRoot_eq_of_zero hΛ hc hx₀ h0]
  exact h0

/-- **The log–affine gap is positive left of its root.** For real numbers `Λ > 0` and `c > 1` and
every `x` with `0 < x < logAffineRoot Λ c`, `0 < logAffineGap Λ c x`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the analysis of the
final-size inequality after (4.13). -/
theorem logAffineGap_pos_of_lt_logAffineRoot {Λ c x : ℝ} (hΛ : 0 < Λ) (hc : 1 < c)
    (hx : 0 < x) (hxr : x < logAffineRoot Λ c) : 0 < logAffineGap Λ c x :=
  (sign_of_zero hΛ hc (logAffineRoot_mem_Ioo hΛ hc) (logAffineGap_logAffineRoot hΛ hc)).1 x hx
    hxr

/-- **The log–affine gap is negative between its root and `1`.** For real numbers `Λ > 0` and
`c > 1` and every `x` with `logAffineRoot Λ c < x ≤ 1`, `logAffineGap Λ c x < 0`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the analysis of the
final-size inequality after (4.13). -/
theorem logAffineGap_neg_of_logAffineRoot_lt {Λ c x : ℝ} (hΛ : 0 < Λ) (hc : 1 < c)
    (hrx : logAffineRoot Λ c < x) (hx : x ≤ 1) : logAffineGap Λ c x < 0 :=
  (sign_of_zero hΛ hc (logAffineRoot_mem_Ioo hΛ hc) (logAffineGap_logAffineRoot hΛ hc)).2 x hrx
    hx

/-- **The root is the only zero of the log–affine gap in `(0, 1]`.** For real numbers `Λ > 0`
and `c > 1` and every `x` with `0 < x ≤ 1` and `logAffineGap Λ c x = 0`,
`x = logAffineRoot Λ c`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the unique root
`x*` after (4.13). -/
theorem eq_logAffineRoot_of_logAffineGap_eq_zero {Λ c x : ℝ} (hΛ : 0 < Λ) (hc : 1 < c)
    (hx : 0 < x) (hx1 : x ≤ 1) (h0 : logAffineGap Λ c x = 0) : x = logAffineRoot Λ c := by
  rcases lt_trichotomy x (logAffineRoot Λ c) with hlt | heq | hgt
  · exact absurd h0 (logAffineGap_pos_of_lt_logAffineRoot hΛ hc hx hlt).ne'
  · exact heq
  · exact absurd h0 (logAffineGap_neg_of_logAffineRoot_lt hΛ hc hgt hx1).ne

/-- **Unique zero of the log–affine gap in `(0, 1)`.** For real numbers `Λ > 0` and `c > 1`,
there is exactly one `x ∈ (0, 1)` with `logAffineGap Λ c x = 0`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the unique root
`x* ∈ (0, 1)` after (4.13). -/
theorem existsUnique_logAffineGap_eq_zero {Λ c : ℝ} (hΛ : 0 < Λ) (hc : 1 < c) :
    ∃! x, x ∈ Ioo (0 : ℝ) 1 ∧ logAffineGap Λ c x = 0 :=
  ⟨logAffineRoot Λ c, ⟨logAffineRoot_mem_Ioo hΛ hc, logAffineGap_logAffineRoot hΛ hc⟩,
    fun _ hx => eq_logAffineRoot_of_logAffineGap_eq_zero hΛ hc hx.1.1 hx.1.2.le hx.2⟩

/-- **A nonpositive log–affine gap bounds `x` from beneath by the root.** For real numbers `Λ > 0`
and `c > 1` and every `x > 0` with `logAffineGap Λ c x ≤ 0`, `logAffineRoot Λ c ≤ x`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the final-size
bound after (4.13). -/
theorem logAffineRoot_le_of_logAffineGap_nonpos {Λ c x : ℝ} (hΛ : 0 < Λ) (hc : 1 < c)
    (hx : 0 < x) (hg : logAffineGap Λ c x ≤ 0) : logAffineRoot Λ c ≤ x :=
  not_lt.1 fun hlt => absurd hg (not_le.2 (logAffineGap_pos_of_lt_logAffineRoot hΛ hc hx hlt))

/-- **The log–affine gap decreases strictly in `Λ`.** For real numbers `Λ₁ < Λ₂` and `x < c`,
`logAffineGap Λ₂ c x < logAffineGap Λ₁ c x`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the dependence of
the final-size bound on `Λ = β (1 - ρ_0) S_0 / k` after (4.13). -/
theorem logAffineGap_lt_logAffineGap_of_lt {Λ₁ Λ₂ c x : ℝ} (hΛ : Λ₁ < Λ₂) (hx : x < c) :
    logAffineGap Λ₂ c x < logAffineGap Λ₁ c x := by
  simp only [logAffineGap]
  nlinarith [mul_pos (sub_pos.2 hΛ) (sub_pos.2 hx)]

/-- **The root of the log–affine gap decreases strictly in `Λ`.** For a real number `c > 1`,
`Λ ↦ logAffineRoot Λ c` is strictly decreasing on `(0, ∞)`.

Source: S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with
information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the dependence of
the final-size bound `x*` on `Λ = β (1 - ρ_0) S_0 / k` after (4.13). -/
theorem strictAntiOn_logAffineRoot {c : ℝ} (hc : 1 < c) :
    StrictAntiOn (fun Λ => logAffineRoot Λ c) (Ioi 0) := by
  intro Λ₁ hΛ₁ Λ₂ hΛ₂ h12
  simp only
  have hΛ₁ : 0 < Λ₁ := hΛ₁
  have hΛ₂ : 0 < Λ₂ := hΛ₂
  have hx₂ := logAffineRoot_mem_Ioo hΛ₂ hc
  have h0 := logAffineGap_logAffineRoot hΛ₂ hc
  have hgt : 0 < logAffineGap Λ₁ c (logAffineRoot Λ₂ c) := by
    have := logAffineGap_lt_logAffineGap_of_lt h12 (hx₂.2.trans hc)
    linarith
  refine lt_of_not_ge fun hle => ?_
  rcases hle.eq_or_lt with heq | hlt
  · rw [← heq] at hgt
    exact absurd (logAffineGap_logAffineRoot hΛ₁ hc) hgt.ne'
  · exact absurd hgt (not_lt.2 (logAffineGap_neg_of_logAffineRoot_lt hΛ₁ hc hlt hx₂.2.le).le)

end Real
