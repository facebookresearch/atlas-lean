/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ShiftedExponentialDelayRoots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Domains.Biology.Epidemiology.InfectionRateFeedback

/-!
# A right half-plane root beyond the critical shifted-exponential delay

This module proves `shiftedExpDelay_exists_root_re_pos`: for `γ, δ > 0` and
`d > d⋆`, the shifted-exponential characteristic equation `z ^ 2 + δ z + γ δ e^{-z d} = 0`
has a root with positive real part.

The proof parametrizes candidate roots by the phase `θ = y d`. For each phase, eliminating
the exponential between the real and imaginary equations leaves a quadratic in `x` with an
explicit root, which vanishes at the angle `θ₀ ∈ (0, π/2)` with `θ₀ tan θ₀ = δ d` and is
positive on `(θ₀, π)`. The remaining scalar equation is solved on `[θ₀, θ₁]` by the
intermediate value theorem, positive at `θ₀` and negative at `θ₁ = π - π / (4 γ d)`.

Sources: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 3, and
Appendix G, Eqs. (27)–(29).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.InfectionRateFeedbackShiftedExpDelayExistsRootRePos

open Real Set Filter
open scoped Topology
open Domains.Biology.Epidemiology.InfectionRateFeedback
open MetaMathlibExt.ShiftedExponentialDelay

/-- The larger quadratic root is positive when the constant term is negative. -/
private theorem quad_pos_root (B Cq Δ : ℝ) (hΔ : Δ = B ^ 2 - 4 * Cq)
    (hCq : Cq < 0) : 0 < (-B + √Δ) / 2 := by
  have hBΔ : B ^ 2 < Δ := by linarith
  have hsqrt : |B| < √Δ := by
    have h : |B| ^ 2 < Δ := by rw [sq_abs]; exact hBΔ
    exact Real.lt_sqrt_of_sq_lt h
  have hlt : B < √Δ := lt_of_le_of_lt (le_abs_self B) hsqrt
  linarith

/-- Sine of the critical angle `arctan (δ / ω⋆)`. -/
private theorem sin_criticalAngle (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) :
    sin (arctan (δ / criticalFrequency γ δ)) = criticalFrequency γ δ / γ := by
  have hω := criticalFrequency_pos hγ.ne' hδ.ne'
  have hroot := charFun_criticalDelay_I_mul hγ hδ
  rw [charFun_eq_zero_iff] at hroot
  have hre : (Complex.I * (criticalFrequency γ δ : ℂ)).re = 0 := by simp
  have him : (Complex.I * (criticalFrequency γ δ : ℂ)).im = criticalFrequency γ δ := by simp
  rw [hre, him] at hroot
  have hexp : exp (-((0 : ℝ) * criticalDelay γ δ)) = 1 := by simp
  rw [hexp] at hroot
  have hωd : criticalFrequency γ δ * criticalDelay γ δ =
      arctan (δ / criticalFrequency γ δ) := by
    rw [criticalDelay_eq_arctan hγ hδ]
    field_simp
  rw [← hωd]
  have h2 := hroot.2
  have h2s : δ * criticalFrequency γ δ
      = δ * (γ * sin (criticalFrequency γ δ * criticalDelay γ δ)) := by
    linear_combination h2
  have h3 : criticalFrequency γ δ
      = γ * sin (criticalFrequency γ δ * criticalDelay γ δ) :=
    mul_left_cancel₀ hδ.ne' h2s
  rw [eq_div_iff hγ.ne']
  linarith [h3]

/-- Cosine of the critical angle `arctan (δ / ω⋆)`. -/
private theorem cos_criticalAngle (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) :
    cos (arctan (δ / criticalFrequency γ δ)) =
      criticalFrequency γ δ ^ 2 / (γ * δ) := by
  have hω := criticalFrequency_pos hγ.ne' hδ.ne'
  have hroot := charFun_criticalDelay_I_mul hγ hδ
  rw [charFun_eq_zero_iff] at hroot
  have hre : (Complex.I * (criticalFrequency γ δ : ℂ)).re = 0 := by simp
  have him : (Complex.I * (criticalFrequency γ δ : ℂ)).im = criticalFrequency γ δ := by simp
  rw [hre, him] at hroot
  have hexp : exp (-((0 : ℝ) * criticalDelay γ δ)) = 1 := by simp
  rw [hexp] at hroot
  have hωd : criticalFrequency γ δ * criticalDelay γ δ =
      arctan (δ / criticalFrequency γ δ) := by
    rw [criticalDelay_eq_arctan hγ hδ]
    field_simp
  rw [← hωd]
  have h1 := hroot.1
  have h1s : γ * δ * cos (criticalFrequency γ δ * criticalDelay γ δ)
      = criticalFrequency γ δ ^ 2 := by
    linear_combination h1
  have hγδ : (0 : ℝ) < γ * δ := mul_pos hγ hδ
  rw [eq_div_iff hγδ.ne']
  linarith [h1s]

/-- The critical angle times its tangent is `δ d⋆`. -/
private theorem criticalAngle_mul_tan (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) :
    arctan (δ / criticalFrequency γ δ) * tan (arctan (δ / criticalFrequency γ δ)) =
      δ * criticalDelay γ δ := by
  have hω := criticalFrequency_pos hγ.ne' hδ.ne'
  rw [tan_arctan, criticalDelay_eq_arctan hγ hδ]
  field_simp

/-- The phase function vanishes at the critical angle. -/
private theorem psi_criticalAngle (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) :
    γ * sin (arctan (δ / criticalFrequency γ δ)) ^ 2 -
      δ * cos (arctan (δ / criticalFrequency γ δ)) = 0 := by
  rw [sin_criticalAngle γ δ hγ hδ, cos_criticalAngle γ δ hγ hδ]
  field_simp
  ring

/-- The critical delay is at least `1 / γ`. -/
private theorem one_div_le_criticalDelay (γ δ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ) :
    1 / γ ≤ criticalDelay γ δ := by
  have hω := criticalFrequency_pos hγ.ne' hδ.ne'
  have hsin := sin_criticalAngle γ δ hγ hδ
  have hθc : 0 < arctan (δ / criticalFrequency γ δ) :=
    arctan_pos.2 (div_pos hδ hω)
  have hle : sin (arctan (δ / criticalFrequency γ δ)) ≤
      arctan (δ / criticalFrequency γ δ) := Real.sin_le hθc.le
  rw [criticalDelay_eq_arctan hγ hδ]
  calc (1 : ℝ) / γ
      = sin (arctan (δ / criticalFrequency γ δ)) / criticalFrequency γ δ := by
        rw [hsin]; field_simp
    _ ≤ arctan (δ / criticalFrequency γ δ) / criticalFrequency γ δ := by
        rw [div_le_div_iff₀ hω hω]
        exact mul_le_mul_of_nonneg_right hle hω.le

/-- There is an angle in `(0, π/2)` with `θ * tan θ = δ * d`. -/
private theorem exists_mul_tan (δ d : ℝ) (hδ : 0 < δ) (hd : 0 < d) :
    ∃ θ₀ ∈ Ioo 0 (π / 2), θ₀ * tan θ₀ = δ * d := by
  set a : ℝ := arctan (δ * d + 1) with ha
  have ht0 : 0 < δ * d + 1 := by positivity
  have ha0 : 0 < a := by rw [ha]; exact arctan_pos.2 ht0
  have ha1 : a < π / 2 := by rw [ha]; exact arctan_lt_pi_div_two _
  have htan_a : tan a = δ * d + 1 := by rw [ha]; exact tan_arctan _
  have hga : δ * d < a * tan a := by
    have h1 : arctan (δ * d + 1)⁻¹ = π / 2 - a := by
      rw [ha]; exact arctan_inv_of_pos ht0
    have hu : 0 < (δ * d + 1)⁻¹ := by positivity
    have h2 : arctan (δ * d + 1)⁻¹ < (δ * d + 1)⁻¹ := arctan_lt_self hu
    have hpi : (2 : ℝ) < π := by linarith [Real.pi_gt_d4]
    have h3 : π / 2 - (δ * d + 1)⁻¹ < a := by linarith [h1, h2]
    have h5 : (δ * d) / (δ * d + 1) ≤ π / 2 - (δ * d + 1)⁻¹ := by
      have h6 : (δ * d) / (δ * d + 1) = 1 - (δ * d + 1)⁻¹ := by
        field_simp
        ring
      rw [h6]
      linarith [hpi]
    have h4 : (δ * d) / (δ * d + 1) < a := lt_of_le_of_lt h5 h3
    have h7 : δ * d < a * (δ * d + 1) := by
      have hmul := mul_lt_mul_of_pos_right h4 ht0
      rwa [div_mul_cancel₀ _ ht0.ne'] at hmul
    rwa [htan_a]
  have hcos : ∀ θ ∈ Icc 0 a, cos θ ≠ 0 := by
    intro θ hθ
    have hmem : θ ∈ Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith [hθ.1, Real.pi_pos], lt_of_le_of_lt hθ.2 ha1⟩
    exact (cos_pos_of_mem_Ioo hmem).ne'
  have htan : ContinuousOn tan (Icc 0 a) := by
    have h : ContinuousOn (fun θ => sin θ / cos θ) (Icc 0 a) :=
      continuous_sin.continuousOn.div continuous_cos.continuousOn hcos
    have heq : (fun θ => sin θ / cos θ) = tan := by
      funext θ; exact (tan_eq_sin_div_cos θ).symm
    rwa [heq] at h
  have hcont : ContinuousOn (fun θ => θ * tan θ - δ * d) (Icc 0 a) :=
    (continuousOn_id.mul htan).sub continuousOn_const
  have hg0 : (fun θ => θ * tan θ - δ * d) 0 < 0 := by
    simp only [zero_mul, zero_sub]
    exact neg_lt_zero.2 (mul_pos hδ hd)
  have hga' : (0 : ℝ) < (fun θ => θ * tan θ - δ * d) a := by
    change (0 : ℝ) < a * tan a - δ * d
    linarith [hga]
  obtain ⟨θ₀, hθ₀mem, hθ₀eq⟩ :=
    intermediate_value_Icc ha0.le hcont ⟨hg0.le, hga'.le⟩
  have hθ₀ne : θ₀ ≠ 0 := by
    rintro rfl
    simp only [zero_mul, zero_sub] at hθ₀eq
    have hpos := mul_pos hδ hd
    linarith
  refine ⟨θ₀, ⟨lt_of_le_of_ne' hθ₀mem.1 hθ₀ne, lt_of_le_of_lt hθ₀mem.2 ha1⟩, ?_⟩
  have heq : θ₀ * tan θ₀ - δ * d = 0 := hθ₀eq
  linarith

/-- Discriminant identity for the phase quadratic. -/
private theorem discr_eq (δ y s c B Cq Δ : ℝ) (hB : B = δ + 2 * y * (c / s))
    (hCq : Cq = δ * y * (c / s) - y ^ 2) (hΔ : Δ = δ ^ 2 + 4 * y ^ 2 / s ^ 2)
    (hs0 : s ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1) : Δ = B ^ 2 - 4 * Cq := by
  have key : B ^ 2 - 4 * Cq - Δ = 4 * y ^ 2 / s ^ 2 * (s ^ 2 + c ^ 2 - 1) := by
    rw [hB, hCq, hΔ]
    field_simp
    ring
  rw [(by linarith : s ^ 2 + c ^ 2 - 1 = 0)] at key
  simp only [mul_zero] at key
  linarith

/-- The phase quadratic's constant term is negative past `θ₀`. -/
private theorem phaseconst_neg (θ₀ θ δ d : ℝ) (hθ₀mem : θ₀ ∈ Ioo 0 (π / 2))
    (hθ₀eq : θ₀ * tan θ₀ = δ * d) (hθlo : θ₀ < θ) (hθhi : θ < π) (hδ : 0 < δ)
    (hd : 0 < d) : δ * (θ / d) * (cos θ / sin θ) - (θ / d) ^ 2 < 0 := by
  have hθ₀pos : 0 < θ₀ := hθ₀mem.1
  have hθpos : 0 < θ := hθ₀pos.trans hθlo
  have hθd : 0 < θ / d := div_pos hθpos hd
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθpos hθhi
  have htan0 : tan θ₀ = δ * d / θ₀ := by
    rw [eq_div_iff hθ₀pos.ne']
    linarith [hθ₀eq]
  have htan0pos : 0 < tan θ₀ := by
    rw [htan0]; exact div_pos (mul_pos hδ hd) hθ₀pos
  have key : δ * d * cos θ < θ * sin θ := by
    rcases lt_or_ge θ (π / 2) with hlt | hle
    · have hmem0 : θ₀ ∈ Ioo (-(π / 2)) (π / 2) :=
        ⟨by linarith [hθ₀pos, Real.pi_pos], hθ₀mem.2⟩
      have hmem : θ ∈ Ioo (-(π / 2)) (π / 2) :=
        ⟨by linarith [hθpos, Real.pi_pos], hlt⟩
      have htanlt : tan θ₀ < tan θ :=
        (Real.strictMonoOn_tan.lt_iff_lt hmem0 hmem).2 hθlo
      have hmul : θ₀ * tan θ₀ < θ * tan θ :=
        calc θ₀ * tan θ₀ < θ * tan θ₀ := mul_lt_mul_of_pos_right hθlo htan0pos
          _ ≤ θ * tan θ := mul_le_mul_of_nonneg_left htanlt.le hθpos.le
      rw [hθ₀eq, tan_eq_sin_div_cos] at hmul
      have hcos : 0 < cos θ := cos_pos_of_mem_Ioo hmem
      have hmul2 : δ * d * cos θ < θ * (sin θ / cos θ) * cos θ :=
        mul_lt_mul_of_pos_right hmul hcos
      have hrhs : θ * (sin θ / cos θ) * cos θ = θ * sin θ := by
        rw [mul_assoc, div_mul_cancel₀ _ hcos.ne']
      rwa [hrhs] at hmul2
    · rcases eq_or_lt_of_le hle with heq | hlt'
      · have hcos0 : cos θ = 0 := by rw [← heq]; exact cos_pi_div_two
        rw [hcos0, mul_zero]
        exact mul_pos hθpos hsin
      · have hcosneg : cos θ < 0 :=
          cos_neg_of_pi_div_two_lt_of_lt hlt' (by linarith [hθhi, Real.pi_pos])
        have hneg : δ * d * cos θ < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hδ hd) hcosneg
        have hpos : 0 < θ * sin θ := mul_pos hθpos hsin
        linarith
  have hsd : (0 : ℝ) < sin θ * d := mul_pos hsin hd
  have heq : (δ * (θ / d) * (cos θ / sin θ) - (θ / d) ^ 2) * (sin θ * d)
      = θ * (δ * d * cos θ - θ * sin θ) / d := by
    field_simp
  have hneg : θ * (δ * d * cos θ - θ * sin θ) / d < 0 := by
    have hnum : θ * (δ * d * cos θ - θ * sin θ) < 0 :=
      mul_neg_of_pos_of_neg hθpos (by linarith [key])
    have hpos : (0 : ℝ) < -(θ * (δ * d * cos θ - θ * sin θ)) / d :=
      div_pos (neg_pos.2 hnum) hd
    rw [neg_div] at hpos
    exact neg_pos.1 hpos
  have h3 : (δ * (θ / d) * (cos θ / sin θ) - (θ / d) ^ 2) * (sin θ * d)
      < 0 * (sin θ * d) := by
    rw [heq]
    simpa using hneg
  by_contra hle
  push Not at hle
  have hge := mul_le_mul_of_nonneg_right hle hsd.le
  linarith [h3, hge]

/-- The cosine-sine ratio at `θ₀` is `θ₀ / (δ d)`. -/
private theorem delta_cos_div_sin (θ₀ δ d : ℝ) (hθ₀mem : θ₀ ∈ Ioo 0 (π / 2))
    (hθ₀eq : θ₀ * tan θ₀ = δ * d) (hd : 0 < d) :
    δ * (cos θ₀ / sin θ₀) = θ₀ / d := by
  have hθ₀pos := hθ₀mem.1
  have hsin : 0 < sin θ₀ :=
    sin_pos_of_pos_of_lt_pi hθ₀pos (lt_trans hθ₀mem.2 (by linarith [Real.pi_pos]))
  have hcos : 0 < cos θ₀ :=
    cos_pos_of_mem_Ioo ⟨by linarith [hθ₀pos, Real.pi_pos], hθ₀mem.2⟩
  have htan : θ₀ * (sin θ₀ / cos θ₀) = δ * d := by
    rw [← tan_eq_sin_div_cos]; exact hθ₀eq
  have h1 : θ₀ * sin θ₀ = δ * d * cos θ₀ := by
    have hmul := congrArg (· * cos θ₀) htan
    change θ₀ * (sin θ₀ / cos θ₀) * cos θ₀ = δ * d * cos θ₀ at hmul
    rwa [mul_assoc, div_mul_cancel₀ _ hcos.ne'] at hmul
  field_simp
  linarith [h1]

/-- The phase quadratic's constant term vanishes at `θ₀`. -/
private theorem phaseconst_eq_zero_at (θ₀ δ d : ℝ) (hθ₀mem : θ₀ ∈ Ioo 0 (π / 2))
    (hθ₀eq : θ₀ * tan θ₀ = δ * d) (hd : 0 < d) :
    δ * (θ₀ / d) * (cos θ₀ / sin θ₀) - (θ₀ / d) ^ 2 = 0 := by
  have h2 := delta_cos_div_sin θ₀ δ d hθ₀mem hθ₀eq hd
  calc δ * (θ₀ / d) * (cos θ₀ / sin θ₀) - (θ₀ / d) ^ 2
      = (θ₀ / d) * (δ * (cos θ₀ / sin θ₀)) - (θ₀ / d) ^ 2 := by ring
    _ = (θ₀ / d) * (θ₀ / d) - (θ₀ / d) ^ 2 := by rw [h2]
    _ = 0 := by ring

/-- The phase quadratic root is zero when the constant term vanishes. -/
private theorem quad_root_zero (B Cq Δ : ℝ) (hΔ : Δ = B ^ 2 - 4 * Cq)
    (hCq : Cq = 0) (hB : 0 < B) : (-B + √Δ) / 2 = 0 := by
  have hΔB : Δ = B ^ 2 := by linarith
  have hsqrt : √Δ = B := by
    rw [hΔB, Real.sqrt_sq_eq_abs, abs_of_pos hB]
  rw [hsqrt]
  ring

/-- The phase root is positive past `θ₀`. -/
private theorem phase_root_pos (θ₀ θ δ d : ℝ) (hθ₀mem : θ₀ ∈ Ioo 0 (π / 2))
    (hθ₀eq : θ₀ * tan θ₀ = δ * d) (hθlo : θ₀ < θ) (hθhi : θ < π) (hδ : 0 < δ)
    (hd : 0 < d) :
    0 < (-(δ + 2 * (θ / d) * (cos θ / sin θ)) +
      √(δ ^ 2 + 4 * (θ / d) ^ 2 / sin θ ^ 2)) / 2 := by
  have hCq := phaseconst_neg θ₀ θ δ d hθ₀mem hθ₀eq hθlo hθhi hδ hd
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi (hθ₀mem.1.trans hθlo) hθhi
  have hΔ := discr_eq δ (θ / d) (sin θ) (cos θ) _ _ _ rfl rfl rfl hsin.ne'
    (sin_sq_add_cos_sq θ)
  exact quad_pos_root _ _ _ hΔ hCq

/-- The angle `θ₀` exceeds the critical angle. -/
private theorem theta0_gt_criticalAngle (θ₀ γ δ d : ℝ) (hγ : 0 < γ) (hδ : 0 < δ)
    (hd : criticalDelay γ δ < d) (hθ₀mem : θ₀ ∈ Ioo 0 (π / 2))
    (hθ₀eq : θ₀ * tan θ₀ = δ * d) :
    arctan (δ / criticalFrequency γ δ) < θ₀ := by
  have hω := criticalFrequency_pos hγ.ne' hδ.ne'
  have hθc0 : 0 < arctan (δ / criticalFrequency γ δ) :=
    arctan_pos.2 (div_pos hδ hω)
  have hθc1 : arctan (δ / criticalFrequency γ δ) < π / 2 := arctan_lt_pi_div_two _
  have hd0 : 0 < d := by
    have h1 := one_div_le_criticalDelay γ δ hγ hδ
    have h2 : (0 : ℝ) < 1 / γ := by positivity
    linarith
  have htan0pos : 0 < tan θ₀ := by
    have htan0' : tan θ₀ = δ * d / θ₀ := by
      rw [eq_div_iff hθ₀mem.1.ne']
      linarith [hθ₀eq]
    rw [htan0']
    exact div_pos (mul_pos hδ hd0) hθ₀mem.1
  have hθc_eq := criticalAngle_mul_tan γ δ hγ hδ
  have hlt : δ * criticalDelay γ δ < δ * d := mul_lt_mul_of_pos_left hd hδ
  have hmem0 : θ₀ ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [hθ₀mem.1, Real.pi_pos], hθ₀mem.2⟩
  have hmemc : arctan (δ / criticalFrequency γ δ) ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [hθc0, Real.pi_pos], hθc1⟩
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt'
  · have hcon : θ₀ * tan θ₀
        = arctan (δ / criticalFrequency γ δ) *
          tan (arctan (δ / criticalFrequency γ δ)) := by rw [heq]
    rw [hθ₀eq, hθc_eq] at hcon
    linarith
  · have htanlt : tan θ₀ < tan (arctan (δ / criticalFrequency γ δ)) :=
      (Real.strictMonoOn_tan.lt_iff_lt hmem0 hmemc).2 hlt'
    have hprod : θ₀ * tan θ₀ < arctan (δ / criticalFrequency γ δ) *
        tan (arctan (δ / criticalFrequency γ δ)) :=
      calc θ₀ * tan θ₀ < arctan (δ / criticalFrequency γ δ) * tan θ₀ :=
            mul_lt_mul_of_pos_right hlt' htan0pos
        _ ≤ arctan (δ / criticalFrequency γ δ) *
            tan (arctan (δ / criticalFrequency γ δ)) :=
            mul_le_mul_of_nonneg_left htanlt.le hθc0.le
    rw [hθ₀eq, hθc_eq] at hprod
    linarith

/-- **A root in the right half-plane beyond the critical delay (Corollary 3).** Let `γ > 0`,
`δ > 0` and `d > d⋆ = MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ`. Then
`z ^ 2 + δ z + γ δ e^{-z d} = 0` has a root with positive real part.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 3, and
Appendix G, Eqs. (27)–(29). -/
public theorem shiftedExpDelay_exists_root_re_pos {γ δ d : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hd : MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ < d) :
    ∃ z : ℂ, MetaMathlibExt.ShiftedExponentialDelay.charFun γ δ d z = 0 ∧ 0 < z.re := by
  have hω := criticalFrequency_pos hγ.ne' hδ.ne'
  have hdc_ge := one_div_le_criticalDelay γ δ hγ hδ
  have hdc_pos : (0 : ℝ) < criticalDelay γ δ := by
    have h2 : (0 : ℝ) < 1 / γ := by positivity
    linarith
  have hd0 : 0 < d := hdc_pos.trans hd
  have hγd1 : (1 : ℝ) < γ * d := by
    have h1 : (1 : ℝ) ≤ criticalDelay γ δ * γ := (div_le_iff₀ hγ).1 hdc_ge
    have h2 : criticalDelay γ δ * γ < d * γ := mul_lt_mul_of_pos_right hd hγ
    linarith [h1, h2]
  obtain ⟨θ₀, hθ₀mem, hθ₀eq⟩ := exists_mul_tan δ d hδ hd0
  set θc := arctan (δ / criticalFrequency γ δ) with hθc
  have hθc0 : 0 < θc := arctan_pos.2 (div_pos hδ hω)
  have hθc1 : θc < π / 2 := arctan_lt_pi_div_two _
  have hθ₀pos := hθ₀mem.1
  have hθc_lt : θc < θ₀ := theta0_gt_criticalAngle θ₀ γ δ d hγ hδ hd hθ₀mem hθ₀eq
  set y : ℝ → ℝ := fun θ => θ / d with hy
  set B : ℝ → ℝ := fun θ => δ + 2 * y θ * (cos θ / sin θ) with hB
  set Cq : ℝ → ℝ := fun θ => δ * y θ * (cos θ / sin θ) - y θ ^ 2 with hCq
  set Dd : ℝ → ℝ := fun θ => δ ^ 2 + 4 * y θ ^ 2 / sin θ ^ 2 with hDd
  set xf : ℝ → ℝ := fun θ => (-B θ + √(Dd θ)) / 2 with hxf
  set H : ℝ → ℝ := fun θ => γ * δ * exp (-(xf θ * d)) * sin θ - y θ * (2 * xf θ + δ)
    with hH
  set θ₁ : ℝ := π - π / (4 * γ * d) with hθ₁
  have hγd : 0 < γ * d := mul_pos hγ hd0
  have hθ₁lo : π / 2 < θ₁ := by
    have h1 : π / (4 * γ * d) < π / 2 := by
      have h2 : (0 : ℝ) < π * (4 * γ * d - 2) := by
        have h3 : (0 : ℝ) < 4 * γ * d - 2 := by linarith [hγd1]
        exact mul_pos Real.pi_pos h3
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [h2]
    rw [hθ₁]
    linarith
  have hθ₁hi : θ₁ < π := by
    have h1 : (0 : ℝ) < π / (4 * γ * d) := div_pos Real.pi_pos (by positivity)
    rw [hθ₁]
    linarith
  have hθ₀θ₁ : θ₀ < θ₁ := hθ₀mem.2.trans hθ₁lo
  have hθ₁pos : 0 < θ₁ := hθ₀pos.trans hθ₀θ₁
  have hx1 : 0 < xf θ₁ := phase_root_pos θ₀ θ₁ δ d hθ₀mem hθ₀eq hθ₀θ₁ hθ₁hi hδ hd0
  have hCq0 : Cq θ₀ = 0 := phaseconst_eq_zero_at θ₀ δ d hθ₀mem hθ₀eq hd0
  have hsin0 : 0 < sin θ₀ :=
    sin_pos_of_pos_of_lt_pi hθ₀pos (lt_trans hθ₀mem.2 (by linarith [Real.pi_pos]))
  have hcos0 : 0 < cos θ₀ :=
    cos_pos_of_mem_Ioo ⟨by linarith [hθ₀pos, Real.pi_pos], hθ₀mem.2⟩
  have hB0 : 0 < B θ₀ := by
    have hy0 : 0 < y θ₀ := div_pos hθ₀pos hd0
    have hdiv : 0 < cos θ₀ / sin θ₀ := div_pos hcos0 hsin0
    have hpos : 0 < δ + 2 * y θ₀ * (cos θ₀ / sin θ₀) := by positivity
    exact hpos
  have hΔ0 : Dd θ₀ = B θ₀ ^ 2 - 4 * Cq θ₀ :=
    discr_eq δ (y θ₀) (sin θ₀) (cos θ₀) (B θ₀) (Cq θ₀) (Dd θ₀) rfl rfl rfl
      hsin0.ne' (sin_sq_add_cos_sq θ₀)
  have hx0 : xf θ₀ = 0 := quad_root_zero (B θ₀) (Cq θ₀) (Dd θ₀) hΔ0 hCq0 hB0
  have hH0 : 0 < H θ₀ := by
    have hsin_lt : sin θc < sin θ₀ :=
      sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθc0, Real.pi_pos])
        hθ₀mem.2.le hθc_lt
    have hcos_lt : cos θ₀ < cos θc :=
      cos_lt_cos_of_nonneg_of_le_pi hθc0.le
        (le_trans hθ₀mem.2.le (by linarith [Real.pi_pos])) hθc_lt
    have hsinθc : sin θc = criticalFrequency γ δ / γ :=
      sin_criticalAngle γ δ hγ hδ
    have hψc : γ * sin θc ^ 2 - δ * cos θc = 0 :=
      psi_criticalAngle γ δ hγ hδ
    have hsc_nonneg : 0 ≤ sin θc := by
      rw [hsinθc]; exact (div_pos hω hγ).le
    have hsq : sin θc ^ 2 < sin θ₀ ^ 2 := by
      have h1 : 0 < sin θ₀ - sin θc := sub_pos.2 hsin_lt
      have h2 : 0 < sin θ₀ + sin θc := by linarith [hsin0, hsc_nonneg]
      have h3 := mul_pos h1 h2
      linarith [h3]
    have hψ0 : 0 < γ * sin θ₀ ^ 2 - δ * cos θ₀ := by
      have hA : 0 < γ * (sin θ₀ ^ 2 - sin θc ^ 2) := mul_pos hγ (by linarith [hsq])
      have hB : 0 < δ * (cos θc - cos θ₀) := mul_pos hδ (by linarith [hcos_lt])
      linarith [hψc, hA, hB]
    have h2 := delta_cos_div_sin θ₀ δ d hθ₀mem hθ₀eq hd0
    have hγω : γ * sin θ₀ > θ₀ / d := by
      have hpos : 0 < (γ * sin θ₀ ^ 2 - δ * cos θ₀) / sin θ₀ :=
        div_pos hψ0 hsin0
      have heq : (γ * sin θ₀ ^ 2 - δ * cos θ₀) / sin θ₀
          = γ * sin θ₀ - δ * (cos θ₀ / sin θ₀) := by
        field_simp
      rw [heq, h2] at hpos
      linarith [hpos]
    have hH0eq : H θ₀ = δ * (γ * sin θ₀ - θ₀ / d) := by
      have e1 : xf θ₀ * d = 0 := by rw [hx0, zero_mul]
      have e2 : exp (-(xf θ₀ * d)) = 1 := by rw [e1, neg_zero]; exact exp_zero
      have e3 : 2 * xf θ₀ + δ = δ := by rw [hx0]; ring
      have e4 : y θ₀ = θ₀ / d := rfl
      calc H θ₀ = γ * δ * exp (-(xf θ₀ * d)) * sin θ₀ - y θ₀ * (2 * xf θ₀ + δ) :=
            rfl
        _ = γ * δ * 1 * sin θ₀ - (θ₀ / d) * δ := by rw [e2, e3, e4]
        _ = δ * (γ * sin θ₀ - θ₀ / d) := by ring
    rw [hH0eq]
    have hdiff : 0 < γ * sin θ₀ - θ₀ / d := by linarith [hγω]
    exact mul_pos hδ hdiff
  have hH1 : H θ₁ < 0 := by
    have hsin1 : 0 < sin θ₁ := sin_pos_of_pos_of_lt_pi hθ₁pos hθ₁hi
    have he : exp (-(xf θ₁ * d)) < 1 :=
      exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hx1 hd0))
    have hsin1le : sin θ₁ ≤ π / (4 * γ * d) := by
      have h1 : sin θ₁ = sin (π - θ₁) := (sin_pi_sub θ₁).symm
      have h2 : sin (π - θ₁) ≤ π - θ₁ := Real.sin_le (by linarith [hθ₁hi])
      have h3 : π - θ₁ = π / (4 * γ * d) := by rw [hθ₁]; ring
      rw [h1]
      linarith [h2, h3]
    have hLHS : γ * δ * exp (-(xf θ₁ * d)) * sin θ₁ < δ * π / (4 * d) := by
      have hpos : 0 < γ * δ * sin θ₁ := mul_pos (mul_pos hγ hδ) hsin1
      have hstep1 : γ * δ * exp (-(xf θ₁ * d)) * sin θ₁ < γ * δ * sin θ₁ := by
        have h := mul_lt_mul_of_pos_left he hpos
        linarith [h]
      have hstep2 : γ * δ * sin θ₁ ≤ γ * δ * (π / (4 * γ * d)) :=
        mul_le_mul_of_nonneg_left hsin1le (mul_pos hγ hδ).le
      have heq : γ * δ * (π / (4 * γ * d)) = δ * π / (4 * d) := by
        field_simp
      linarith [hstep1, hstep2, heq]
    have hRHS : δ * π / (4 * d) ≤ (θ₁ / d) * δ := by
      have hπ4 : π / 4 ≤ θ₁ := by linarith [hθ₁lo, Real.pi_pos]
      have hgg : (π / 4) / d * δ ≤ (θ₁ / d) * δ := by
        apply mul_le_mul_of_nonneg_right _ hδ.le
        rw [div_le_div_iff₀ hd0 hd0]
        exact mul_le_mul_of_nonneg_right hπ4 hd0.le
      have heq2 : δ * π / (4 * d) = (π / 4) / d * δ := by
        field_simp
      linarith [hgg, heq2]
    have hBIG : (θ₁ / d) * δ < (θ₁ / d) * (2 * xf θ₁ + δ) :=
      mul_lt_mul_of_pos_left (by linarith [hx1]) (div_pos hθ₁pos hd0)
    have hH1eq : H θ₁
        = γ * δ * exp (-(xf θ₁ * d)) * sin θ₁ - (θ₁ / d) * (2 * xf θ₁ + δ) := by
      simp only [hH, hy]
    rw [hH1eq]
    linarith [hLHS, hRHS, hBIG]
  have hsin_ne : ∀ θ ∈ Icc θ₀ θ₁, sin θ ≠ 0 := by
    intro θ hθ
    have hθpos : 0 < θ := hθ₀pos.trans_le hθ.1
    have hθπ : θ < π := hθ.2.trans_lt hθ₁hi
    exact (sin_pos_of_pos_of_lt_pi hθpos hθπ).ne'
  have hdiv : ContinuousOn (fun θ => cos θ / sin θ) (Icc θ₀ θ₁) :=
    continuous_cos.continuousOn.div continuous_sin.continuousOn hsin_ne
  have hid : ContinuousOn (fun θ => θ / d) (Icc θ₀ θ₁) :=
    continuousOn_id.div_const d
  have hBcont : ContinuousOn B (Icc θ₀ θ₁) := by
    simp only [hB, hy]
    refine continuousOn_const.add ((continuousOn_const.mul hid).mul hdiv)
  have hCqcont : ContinuousOn Cq (Icc θ₀ θ₁) := by
    simp only [hCq, hy]
    refine ((continuousOn_const.mul hid).mul hdiv).sub (hid.pow 2)
  have hDdcont : ContinuousOn Dd (Icc θ₀ θ₁) := by
    simp only [hDd, hy]
    refine continuousOn_const.add ((continuousOn_const.mul (hid.pow 2)).div
      (continuous_sin.continuousOn.pow 2) ?_)
    intro θ hθ
    exact pow_ne_zero 2 (hsin_ne θ hθ)
  have hxfcont : ContinuousOn xf (Icc θ₀ θ₁) := by
    simp only [hxf]
    exact (hBcont.neg.add hDdcont.sqrt).div_const 2
  have hHcont : ContinuousOn H (Icc θ₀ θ₁) := by
    simp only [hH, hy]
    refine ContinuousOn.sub ?_ (hid.mul ?_)
    · refine (continuousOn_const.mul ?_).mul continuous_sin.continuousOn
      exact ContinuousOn.rexp (ContinuousOn.neg (hxfcont.mul continuousOn_const))
    · exact (continuousOn_const.mul hxfcont).add continuousOn_const
  obtain ⟨θstar, hθstarmem, hHstar⟩ :=
    intermediate_value_Icc' hθ₀θ₁.le hHcont ⟨hH1.le, hH0.le⟩
  have hstar_ne : θstar ≠ θ₀ := by
    rintro rfl
    exact hH0.ne' hHstar
  have hθ₀ltstar : θ₀ < θstar := lt_of_le_of_ne' hθstarmem.1 hstar_ne
  have hstarπ : θstar < π := hθstarmem.2.trans_lt hθ₁hi
  have hstarpos : 0 < θstar := hθ₀pos.trans hθ₀ltstar
  have hsinstar : 0 < sin θstar := sin_pos_of_pos_of_lt_pi hstarpos hstarπ
  have hxstar : 0 < xf θstar :=
    phase_root_pos θ₀ θstar δ d hθ₀mem hθ₀eq hθ₀ltstar hstarπ hδ hd0
  have hE : γ * δ * exp (-(xf θstar * d)) * sin θstar
      = y θstar * (2 * xf θstar + δ) := by
    have h : γ * δ * exp (-(xf θstar * d)) * sin θstar
        - y θstar * (2 * xf θstar + δ) = 0 := hHstar
    exact sub_eq_zero.1 h
  set xstar := xf θstar with hxstar_def
  have hstar_eq : xstar ^ 2 + B θstar * xstar + Cq θstar = 0 := by
    have hΔ : Dd θstar = B θstar ^ 2 - 4 * Cq θstar :=
      discr_eq δ (y θstar) (sin θstar) (cos θstar) (B θstar) (Cq θstar)
        (Dd θstar) rfl rfl rfl hsinstar.ne' (sin_sq_add_cos_sq θstar)
    have hDd0 : 0 ≤ δ ^ 2 + 4 * (y θstar) ^ 2 / sin θstar ^ 2 := by positivity
    have hDd0' : 0 ≤ Dd θstar := hDd0
    have hs2 : √(Dd θstar) ^ 2 = Dd θstar := Real.sq_sqrt hDd0'
    have hdisc : discrim (1 : ℝ) (B θstar) (Cq θstar)
        = √(Dd θstar) * √(Dd θstar) := by
      have h1 : discrim (1 : ℝ) (B θstar) (Cq θstar)
          = B θstar ^ 2 - 4 * Cq θstar := by
        simp [discrim]
      have h2 : √(Dd θstar) * √(Dd θstar) = √(Dd θstar) ^ 2 := by ring
      rw [h1, h2, hs2, hΔ]
    have hxf_eq : xstar = (-B θstar + √(Dd θstar)) / 2 := rfl
    have hmem : xstar = (-B θstar + √(Dd θstar)) / (2 * 1)
        ∨ xstar = (-B θstar - √(Dd θstar)) / (2 * 1) := by
      left
      simpa using hxf_eq
    have h := (quadratic_eq_zero_iff one_ne_zero hdisc xstar).mpr hmem
    simpa [pow_two] using h
  have hX : xstar ^ 2 - (y θstar) ^ 2 + δ * xstar
      + (y θstar) * (2 * xstar + δ) * (cos θstar / sin θstar) = 0 := by
    have hst := hstar_eq
    simp only [hB, hCq] at hst ⊢
    linear_combination hst
  have hXs : (xstar ^ 2 - (y θstar) ^ 2 + δ * xstar) * sin θstar
      + (y θstar) * (2 * xstar + δ) * cos θstar = 0 := by
    have h1 : (xstar ^ 2 - (y θstar) ^ 2 + δ * xstar
        + (y θstar) * (2 * xstar + δ) * (cos θstar / sin θstar)) * sin θstar
        = 0 := by
      rw [hX, zero_mul]
    have heq : (xstar ^ 2 - (y θstar) ^ 2 + δ * xstar
        + (y θstar) * (2 * xstar + δ) * (cos θstar / sin θstar)) * sin θstar
        = (xstar ^ 2 - (y θstar) ^ 2 + δ * xstar) * sin θstar
          + (y θstar) * (2 * xstar + δ) * cos θstar := by
      field_simp
    rw [heq] at h1
    exact h1
  have hmul : sin θstar * (xstar ^ 2 - (y θstar) ^ 2 + δ * xstar
      + γ * δ * exp (-(xstar * d)) * cos θstar) = 0 := by
    linear_combination hXs + cos θstar * hE
  have hreal0 : xstar ^ 2 - (y θstar) ^ 2 + δ * xstar
      + γ * δ * exp (-(xstar * d)) * cos θstar = 0 :=
    (mul_eq_zero.1 hmul).resolve_left hsinstar.ne'
  have himag0 : 2 * xstar * (y θstar) + δ * (y θstar)
      - γ * δ * exp (-(xstar * d)) * sin θstar = 0 := by
    linarith [hE]
  have hyd : y θstar * d = θstar := by
    simp only [hy]
    exact div_mul_cancel₀ _ hd0.ne'
  have hreal : xstar ^ 2 - (y θstar) ^ 2 + δ * xstar
      + γ * δ * exp (-(xstar * d)) * cos ((y θstar) * d) = 0 := by
    rw [hyd]
    exact hreal0
  have himag : 2 * xstar * (y θstar) + δ * (y θstar)
      - γ * δ * exp (-(xstar * d)) * sin ((y θstar) * d) = 0 := by
    rw [hyd]
    exact himag0
  refine ⟨⟨xstar, y θstar⟩, ?_, ?_⟩
  · rw [charFun_eq_zero_iff]
    simp only []
    constructor
    · exact hreal
    · exact himag
  · simpa only [] using hxstar

end Domains.Biology.Epidemiology.InfectionRateFeedbackShiftedExpDelayExistsRootRePos
