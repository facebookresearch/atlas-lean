/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.RashevskiiChow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The car-like robot

We distinguish the closed range of the steering control in the planar model from the open
strip of configurations used for controllability with steering rate as the second input.
The turning-rate constraint describes the image of the allowed controls, including at rest.
The brackets, determinant and controllability conclusion are derived here.

## References

* [K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*
  (§13.3.1.3, Fig. 13.10, (13.16)–(13.18), pp. 525–526) (not read; unverified)][lynch2017modern]
-/

@[expose] public section

open Real Set Filter Topology Matrix

namespace MathlibExt.Analysis.Control.CarLike

noncomputable section

variable {ℓ δ ψ v ω : ℝ}

/-- Write `q = (φ, x, y, ψ)` for the heading, rear-axle midpoint `(x, y)` and steering
angle. For wheelbase `ℓ`, the drive field (index `0`) is `(tan ψ / ℓ, cos φ, sin φ, 0)`
and the steering field (index `1`) is `(0, 0, 0, 1)`. The definition covers all real
`ℓ` and `ψ`: division by zero gives zero, so `tan ψ = sin ψ / cos ψ` is also zero
when `cos ψ = 0`.

Source: [K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*
(§13.3.1.3, (13.16), p. 525) (not read; unverified)][lynch2017modern]. -/
def fields (ℓ : ℝ) : Fin 2 → (Fin 4 → ℝ) → Fin 4 → ℝ :=
  ![fun q => ![tan (q 3) / ℓ, cos (q 0), sin (q 0), 0], fun _ => ![0, 0, 0, 1]]

/-- At `q = (φ, x, y, ψ)`, weighting the drive and steering fields by signed speed `v`
and steering rate `w` gives `(v * tan ψ / ℓ, v * cos φ, v * sin φ, w)`. The first three
components describe unicycle motion with heading `φ` and turn rate `v * tan ψ / ℓ`.
The identity holds for every real wheelbase `ℓ` and steering angle `ψ`: division by zero
returns zero, including in `tan ψ = sin ψ / cos ψ` when `cos ψ = 0`.

Source: [K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*
(§13.3.1.3, (13.16)–(13.18), pp. 525–526) (not read; unverified)][lynch2017modern]. -/
theorem kinematics (ℓ v w : ℝ) (q : Fin 4 → ℝ) :
    v • fields ℓ 0 q + w • fields ℓ 1 q =
      ![v * tan (q 3) / ℓ, v * cos (q 0), v * sin (q 0), w] := by
  funext i
  fin_cases i <;> simp [fields, mul_div_assoc]

/-- For wheelbase `ℓ > 0`, steering limit `0 < δ < π / 2` and angle `|ψ| < π / 2`,
the turn-rate bound `|v * tan ψ / ℓ| ≤ |v| * tan δ / ℓ` holds if and only if the signed
speed `v` is zero or `|ψ| ≤ δ`. -/
theorem turnRate_le_iff (hℓ : 0 < ℓ) (hδ : 0 < δ) (hd : δ < π / 2) (hψ : |ψ| < π / 2) :
    |v * tan ψ / ℓ| ≤ |v| * tan δ / ℓ ↔ v = 0 ∨ |ψ| ≤ δ := by
  by_cases hv : v = 0
  · simp [hv]
  have hp : ψ ∈ Ioo (-(π / 2)) (π / 2) := abs_lt.mp hψ
  have hu : δ ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, hd⟩
  have hl : -δ ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  rw [abs_div, abs_mul, abs_of_pos hℓ, div_le_div_iff_of_pos_right hℓ,
    mul_le_mul_iff_right₀ (abs_pos.mpr hv), abs_le, ← tan_neg,
    strictMonoOn_tan.le_iff_le hl hp, strictMonoOn_tan.le_iff_le hp hu, ← abs_le]
  simp [hv]

/-- For wheelbase `ℓ > 0` and steering limit `0 < δ < π / 2`, a signed speed and turn
rate `(v, ω)` are attainable if and only if `|ω| ≤ |v| * tan δ / ℓ`. Attainment means
there is an angle `ψ ∈ [-δ, δ]` with `ω = v * tan ψ / ℓ`. At rest (`v = 0`), the only
attainable turn rate is `ω = 0`. -/
theorem exists_steering_iff (hℓ : 0 < ℓ) (hδ : 0 < δ) (hd : δ < π / 2) :
    (∃ ψ : ℝ, |ψ| ≤ δ ∧ ω = v * tan ψ / ℓ) ↔ |ω| ≤ |v| * tan δ / ℓ := by
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    exact (turnRate_le_iff hℓ hδ hd (hψ.trans_lt hd)).2 (.inr hψ)
  intro h
  by_cases hv : v = 0
  · refine ⟨0, by simpa using hδ.le, ?_⟩
    simpa [hv] using h
  have he : ω = v * tan (arctan (ω * ℓ / v)) / ℓ := by
    rw [tan_arctan]
    field_simp
  refine ⟨_, ?_, he⟩
  have hb := (turnRate_le_iff hℓ hδ hd (abs_lt.mpr (arctan_mem_Ioo (ω * ℓ / v)))
    (v := v)).mp (he ▸ h : |v * tan (arctan (ω * ℓ / v)) / ℓ| ≤ |v| * tan δ / ℓ)
  exact hb.resolve_left hv

/-- For any heading `φ`, signed speed `v ≠ 0`, wheelbase `ℓ > 0` and steering angle
`|ψ| ≤ δ` with `0 < δ < π / 2`, the planar speed is `√((v * cos φ)² + (v * sin φ)²) = |v|`.
Dividing the absolute heading rate by the planar speed gives the curvature
`|v * tan ψ / ℓ| / |v| = |tan ψ| / ℓ ≤ 1 / (ℓ / tan δ)`, bounded above by the reciprocal
of the minimum turning radius `ℓ / tan δ`. -/
theorem speed_and_curvature (hℓ : 0 < ℓ) (hδ : 0 < δ) (hd : δ < π / 2)
    (hψ : |ψ| ≤ δ) (hv : v ≠ 0) (φ : ℝ) :
    √((v * cos φ) ^ 2 + (v * sin φ) ^ 2) = |v| ∧
      |v * tan ψ / ℓ| / |v| = |tan ψ| / ℓ ∧ |tan ψ| / ℓ ≤ 1 / (ℓ / tan δ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sqrt_sq_eq_abs]
  · rw [abs_div, abs_mul, abs_of_pos hℓ]
    field_simp
  · have h := (turnRate_le_iff hℓ hδ hd (hψ.trans_lt hd) (v := 1)).2 (.inr hψ)
    simpa [abs_div, abs_of_pos hℓ, div_div_eq_mul_div] using h

/-- On a circular arc of signed radius `r ≠ 0` about `(a,b)`, let the heading `θ` change
at signed speed `v` divided by `r`. If there is motion at some time in `s`, the arc can
be driven with steering in `[-δ,δ]` throughout `s` iff `|r| ≥ ℓ / tan δ`, for `ℓ > 0` and
`0 < δ < π / 2`. The speed can vary, stop and reverse; either turn direction is allowed. -/
theorem circularArc_iff (hℓ : 0 < ℓ) (hδ : 0 < δ) (hd : δ < π / 2) {r : ℝ}
    (hr : r ≠ 0) (a b : ℝ) {s : Set ℝ} {θ v : ℝ → ℝ}
    (dθ : ∀ t ∈ s, HasDerivAt θ (v t / r) t) (hv : ∃ t ∈ s, v t ≠ 0) :
    (∃ u : ℝ → ℝ, ∀ t ∈ s, |u t| ≤ δ ∧ HasDerivAt θ (v t * tan (u t) / ℓ) t ∧
      HasDerivAt (fun z => a + r * sin (θ z)) (v t * cos (θ t)) t ∧
      HasDerivAt (fun z => b - r * cos (θ z)) (v t * sin (θ t)) t) ↔ ℓ / tan δ ≤ |r| := by
  have htan := tan_pos_of_pos_of_lt_pi_div_two hδ hd
  have hrate : |1 / r| ≤ |(1 : ℝ)| * tan δ / ℓ ↔ ℓ / tan δ ≤ |r| := by
    rw [abs_div, abs_one, one_mul, div_le_div_iff₀ (abs_pos.mpr hr) hℓ, one_mul,
      div_le_iff₀ htan, mul_comm (tan δ)]
  rw [← hrate, ← exists_steering_iff hℓ hδ hd]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨t, ht, hvt⟩ := hv
    refine ⟨u t, (hu t ht).1, mul_left_cancel₀ hvt ?_⟩
    simpa only [← mul_div_assoc, mul_one, one_mul] using (dθ t ht).unique (hu t ht).2.1
  rintro ⟨ψ, hψ, he⟩
  refine ⟨fun _ => ψ, fun t ht => ⟨hψ, ?_, ?_, ?_⟩⟩
  · have he' := congrArg (v t * ·) he
    simp only [← mul_div_assoc, mul_one, one_mul] at he'
    exact he' ▸ dθ t ht
  · convert ((dθ t ht).sin.const_mul r).const_add a using 1
    field_simp
  · convert ((dθ t ht).cos.const_mul r).const_sub b using 1
    field_simp

open scoped ContDiff
open VectorField

local notation "g₁" => fields ℓ 0
local notation "g₂" => fields ℓ 1
local notation "g₃" => lieBracket ℝ g₁ g₂
local notation "g₄" => lieBracket ℝ g₁ g₃

private theorem drive_deriv {q : Fin 4 → ℝ} (hq : |q 3| < π / 2) (z : Fin 4 → ℝ) :
    fderiv ℝ g₁ q z = ![1 / cos (q 3) ^ 2 / ℓ * z 3, -sin (q 0) * z 0,
      cos (q 0) * z 0, 0] := by
  let P (j : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let D := ![(1 / cos (q 3) ^ 2 / ℓ) • P 3, -sin (q 0) • P 0, cos (q 0) • P 0, 0]
  have h : HasFDerivAt g₁ (ContinuousLinearMap.pi D) q := by
    apply (hasFDerivAt_pi (φ := fun i x => fields ℓ 0 x i)).2
    intro i
    fin_cases i
    · exact ((hasDerivAt_tan_of_mem_Ioo (abs_lt.mp hq)).div_const ℓ).comp_hasFDerivAt_of_eq
        (f := fun x : Fin 4 → ℝ => x 3) q (hasFDerivAt_apply 3 q (𝕜 := ℝ)) rfl
    · exact (hasFDerivAt_apply 0 q (𝕜 := ℝ)).cos
    · exact (hasFDerivAt_apply 0 q (𝕜 := ℝ)).sin
    · exact hasFDerivAt_const (0 : ℝ) q
  rw [h.fderiv]
  funext i
  fin_cases i <;> rfl

/-- At principal steering angles, the bracket of the drive and steering fields acts
only on the heading, with coefficient `-sec² ψ / ℓ`. -/
theorem first_bracket {q : Fin 4 → ℝ} (hq : |q 3| < π / 2) :
    g₃ q = ![-(1 / cos (q 3) ^ 2 / ℓ), 0, 0, 0] := by
  have h : HasFDerivAt g₂ (0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) q :=
    hasFDerivAt_const _ _
  rw [lieBracket, h.fderiv, drive_deriv hq]
  funext i
  fin_cases i <;> simp [fields]

/-- Bracketing the drive field with the first bracket gives the lateral direction
scaled by `sec² ψ / ℓ` at every principal steering angle. -/
theorem second_bracket {q : Fin 4 → ℝ} (hq : |q 3| < π / 2) :
    g₄ q = (1 / cos (q 3) ^ 2 / ℓ) • ![0, -sin (q 0), cos (q 0), 0] := by
  -- Locally the first bracket factors through the steering coordinate, which the
  -- drive field does not change.
  let B (s : ℝ) : Fin 4 → ℝ := ![-(1 / cos s ^ 2 / ℓ), 0, 0, 0]
  let p : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 3
  have he : g₃ =ᶠ[𝓝 q] B ∘ p := by
    filter_upwards [p.continuous.abs.continuousAt (Iio_mem_nhds hq)] with z hz
    exact first_bracket hz
  have hB : DifferentiableAt ℝ B (p q) := by
    have hc : cos (p q) ≠ 0 := (cos_pos_of_mem_Ioo (abs_lt.mp hq)).ne'
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · change DifferentiableAt ℝ (fun s => -(1 / cos s ^ 2 / ℓ)) (p q)
      fun_prop (disch := positivity)
    all_goals exact differentiableAt_const _
  have hzero : fderiv ℝ g₃ q (g₁ q) = 0 := by
    rw [he.fderiv_eq, fderiv_comp q hB p.differentiableAt, p.hasFDerivAt.fderiv,
      ContinuousLinearMap.comp_apply, show p (g₁ q) = 0 from rfl, map_zero]
  rw [lieBracket, hzero, drive_deriv hq, first_bracket hq]
  funext i
  fin_cases i <;> simp <;> ring

/-- With positive wheelbase and `|ψ| < π / 2`, the determinant of the drive, steering,
first bracket and second bracket columns, in that order, is `sec⁴ ψ / ℓ²` and is nonzero. -/
theorem bracket_det (hℓ : 0 < ℓ) {q : Fin 4 → ℝ} (hq : |q 3| < π / 2) :
    let M := (Matrix.of ![g₁ q, g₂ q, g₃ q, g₄ q])ᵀ
    M.det = (1 / cos (q 3) ^ 2 / ℓ) ^ 2 ∧ M.det ≠ 0 := by
  intro M
  have he : M.det = (1 / cos (q 3) ^ 2 / ℓ) ^ 2 := by
    dsimp only [M]
    rw [det_transpose, second_bracket hq, first_bracket hq, det_succ_row _ 1,
      Fin.sum_univ_four]
    simp [fields, det_fin_three, Fin.succAbove]
    linear_combination (1 / cos (q 3) ^ 2 / ℓ) ^ 2 * cos_sq_add_sin_sq (q 0)
  refine ⟨he, ?_⟩
  rw [he]
  have := cos_pos_of_mem_Ioo (abs_lt.mp hq)
  positivity

/-- The car fields satisfy the Lie algebra rank condition throughout the principal
steering strip for every positive wheelbase. -/
theorem accessibilitySpace_eq_top (hℓ : 0 < ℓ) {q : Fin 4 → ℝ} (hq : |q 3| < π / 2) :
    accessibilitySpace (fields ℓ) q = ⊤ := by
  have hi := linearIndependent_cols_of_det_ne_zero (bracket_det hℓ hq).2
  apply top_unique
  rw [← hi.span_eq_top_of_card_eq_finrank (by simp)]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have h₁ : g₁ ∈ iteratedLieBrackets (fields ℓ) := iteratedLieBrackets.base 0
  have h₂ : g₂ ∈ iteratedLieBrackets (fields ℓ) := iteratedLieBrackets.base 1
  have h₃ := iteratedLieBrackets.bracket h₁ h₂
  fin_cases i
  · exact Submodule.subset_span ⟨_, h₁, rfl⟩
  · exact Submodule.subset_span ⟨_, h₂, rfl⟩
  · exact Submodule.subset_span ⟨_, h₃, rfl⟩
  · exact Submodule.subset_span ⟨_, iteratedLieBrackets.bracket h₁ h₃, rfl⟩

/-- With `ℓ > 0` and `0 < δ < π / 2`, any two configurations strictly inside the
steering limit can be joined in any positive time by bounded measurable speed and
steering rate. The continuous trajectory stays strictly inside the limit and satisfies
the car equations in integral form. The speed may be negative. -/
theorem controllable (hℓ : 0 < ℓ) (hδ : 0 < δ) (hd : δ < π / 2) {p q : Fin 4 → ℝ}
    (hp : |p 3| < δ) (hq : |q 3| < δ) {T : ℝ} (hT : 0 < T) :
    ∃ u : ℝ → Fin 2 → ℝ, Measurable u ∧ (∃ C, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) ∧
      ∃ x : ℝ → Fin 4 → ℝ, ContinuousOn x (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, |x t 3| < δ) ∧
        x 0 = p ∧ x T = q ∧ ∀ t ∈ Icc 0 T,
          x t = p + ∫ s in (0 : ℝ)..t, u s 0 • g₁ (x s) + u s 1 • g₂ (x s) := by
  let Ω : Set (Fin 4 → ℝ) := {z | |z 3| < δ}
  have ho : IsOpen Ω := isOpen_lt (continuous_apply 3).abs continuous_const
  have hc : Convex ℝ Ω := by
    have he : Ω = (LinearMap.proj 3 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) ⁻¹' Ioo (-δ) δ := by
      ext z
      exact (abs_lt : |z 3| < δ ↔ -δ < z 3 ∧ z 3 < δ)
    rw [he]
    exact (convex_Ioo _ _).linear_preimage _
  have hf (i : Fin 2) : ContDiffOn ℝ ∞ (fields ℓ i) Ω := by
    intro z hz
    have ht : ContDiffAt ℝ ∞ tan (z 3) :=
      contDiffAt_tan.mpr (cos_pos_of_mem_Ioo (abs_lt.mp (lt_trans hz hd))).ne'
    apply ContDiffAt.contDiffWithinAt
    rw [contDiffAt_pi]
    intro j
    fin_cases i <;> fin_cases j <;> dsimp [fields] <;> fun_prop
  have hconn := hc.isConnected ⟨0, by simpa [Ω] using hδ⟩
  simpa only [Fin.sum_univ_two, Ω, mem_ofPred_eq] using
    NonlinearControlWanted.rashevskii_chow (fields ℓ) ho hconn hf
      (fun _ hz => accessibilitySpace_eq_top hℓ (lt_trans hz hd)) (x₀ := p) (x₁ := q) hp hq hT

end

end MathlibExt.Analysis.Control.CarLike
