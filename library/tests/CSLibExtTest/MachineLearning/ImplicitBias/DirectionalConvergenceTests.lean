/-
Copyright (c) 2026 Naveen Raj Govindaraj. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Naveen Raj Govindaraj
-/

module

public import CSLibExt.MachineLearning.ImplicitBias.DirectionalConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Implicit bias tests

The logistic loss `s ↦ log (1 + exp s)`, with the sigmoid `s ↦ exp s / (1 + exp s)` as its
derivative, is in the class `IsSmoothTailLoss` with `β = 1/4` and all tail constants `1`. So on
separable data, gradient descent on logistic regression with a step `η` such that `η L < 8`
converges in direction to the max-margin direction.
-/

open Filter Topology Cslib.MachineLearning.ImplicitBias
open scoped RealInnerProductSpace

public section

namespace CSLibExtTest.MachineLearning.ImplicitBias

/-- The logistic loss of one sample, `log (1 + exp s)`. -/
private noncomputable def logi (s : ℝ) : ℝ := Real.log (1 + Real.exp s)

/-- Its derivative, the sigmoid `exp s / (1 + exp s)`. -/
private noncomputable def sigm (s : ℝ) : ℝ := Real.exp s / (1 + Real.exp s)

private theorem one_add_exp_pos (s : ℝ) : 0 < 1 + Real.exp s := by
  have := Real.exp_pos s
  linarith

private theorem sigm_pos (s : ℝ) : 0 < sigm s := div_pos (Real.exp_pos s) (one_add_exp_pos s)

private theorem logi_pos (s : ℝ) : 0 < logi s := by
  have := Real.exp_pos s
  exact Real.log_pos (by linarith)

/-- The derivative of `x ↦ x/4 - σ x`. -/
private theorem hasDerivAt_quarter_sub_sigm (x : ℝ) :
    HasDerivAt (fun y : ℝ => y / 4 - sigm y)
      (1 / 4 - (Real.exp x * (1 + Real.exp x) - Real.exp x * Real.exp x)
        / (1 + Real.exp x) ^ 2) x := by
  have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun y : ℝ => 1 + Real.exp y) (Real.exp x) x := h1.const_add 1
  have h3 : HasDerivAt (fun y : ℝ => Real.exp y / (1 + Real.exp y))
      ((Real.exp x * (1 + Real.exp x) - Real.exp x * Real.exp x) / (1 + Real.exp x) ^ 2) x :=
    h1.fun_div h2 (one_add_exp_pos x).ne'
  have h4 : HasDerivAt (fun y : ℝ => y / 4) (1 / 4) x := (hasDerivAt_id' x).div_const 4
  exact h4.sub h3

/-- `x ↦ x/4 - σ x` is nondecreasing: the derivative of `σ` is at most `1/4`. -/
private theorem monotone_quarter_sub_sigm : Monotone (fun y : ℝ => y / 4 - sigm y) := by
  refine monotone_of_deriv_nonneg (fun x => (hasDerivAt_quarter_sub_sigm x).differentiableAt)
    (fun x => ?_)
  rw [(hasDerivAt_quarter_sub_sigm x).deriv]
  have hpos := one_add_exp_pos x
  have hd : (Real.exp x * (1 + Real.exp x) - Real.exp x * Real.exp x) / (1 + Real.exp x) ^ 2
      ≤ 1 / 4 := by
    rw [div_le_iff₀ (pow_pos hpos 2)]
    nlinarith [sq_nonneg (1 - Real.exp x)]
  linarith

/-- The gap in the quadratic upper bound at base point `x`. -/
private noncomputable def logiGap (x t : ℝ) : ℝ :=
  logi x + sigm x * (t - x) + (t - x) * (t - x) / 8 - logi t

private theorem hasDerivAt_logiGap (x t : ℝ) :
    HasDerivAt (logiGap x) (sigm x + (t - x) / 4 - sigm t) t := by
  have hid : HasDerivAt (fun s : ℝ => s - x) 1 t := (hasDerivAt_id' t).sub_const x
  have hlin : HasDerivAt (fun s : ℝ => sigm x * (s - x)) (sigm x * 1) t :=
    hid.const_mul (sigm x)
  have hquad : HasDerivAt (fun s : ℝ => (s - x) * (s - x) / 8)
      ((1 * (t - x) + (t - x) * 1) / 8) t := (hid.mul hid).div_const 8
  have hlog : HasDerivAt (fun s : ℝ => logi s) (sigm t) t :=
    ((Real.hasDerivAt_exp t).const_add 1).log (one_add_exp_pos t).ne'
  have h : HasDerivAt
      (fun s : ℝ => logi x + sigm x * (s - x) + (s - x) * (s - x) / 8 - logi s)
      (sigm x * 1 + (1 * (t - x) + (t - x) * 1) / 8 - sigm t) t :=
    ((hlin.const_add (logi x)).add hquad).sub hlog
  exact h.congr_deriv (by ring)

private theorem logiGap_self (x : ℝ) : logiGap x x = 0 := by
  unfold logiGap
  ring

/-- The quadratic upper bound `ℓ y ≤ ℓ x + σ x (y - x) + (y - x)² / 8` for all `x`, `y`. -/
private theorem logi_le_add_sq (x y : ℝ) :
    logi y ≤ logi x + sigm x * (y - x) + (y - x) * (y - x) / 8 := by
  have hdiff : Differentiable ℝ (logiGap x) := fun t => (hasDerivAt_logiGap x t).differentiableAt
  have hkey : 0 ≤ logiGap x y := by
    rcases le_total x y with hxy | hyx
    · have hmono : MonotoneOn (logiGap x) (Set.Ici x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici x) hdiff.continuous.continuousOn
          hdiff.differentiableOn (fun t ht => ?_)
        rw [interior_Ici] at ht
        rw [(hasDerivAt_logiGap x t).deriv]
        have hk := monotone_quarter_sub_sigm (le_of_lt (show x < t from ht))
        simp only at hk
        linarith
      have h := hmono (Set.mem_Ici.mpr (le_refl x)) (Set.mem_Ici.mpr hxy) hxy
      rwa [logiGap_self] at h
    · have hanti : AntitoneOn (logiGap x) (Set.Iic x) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic x) hdiff.continuous.continuousOn
          hdiff.differentiableOn (fun t ht => ?_)
        rw [interior_Iic] at ht
        rw [(hasDerivAt_logiGap x t).deriv]
        have hk := monotone_quarter_sub_sigm (le_of_lt (show t < x from ht))
        simp only at hk
        linarith
      have h := hanti (Set.mem_Iic.mpr hyx) (Set.mem_Iic.mpr (le_refl x)) hyx
      rwa [logiGap_self] at h
  unfold logiGap at hkey
  linarith

/-- The sigmoid is increasing. -/
private theorem sigm_mono {S s : ℝ} (hs : S ≤ s) :
    Real.exp S / (1 + Real.exp S) ≤ Real.exp s / (1 + Real.exp s) := by
  rw [div_le_div_iff₀ (one_add_exp_pos S) (one_add_exp_pos s)]
  have h := Real.exp_le_exp.mpr hs
  nlinarith [h]

/-- `log (1 + exp s) → 0` as `s → -∞`. -/
private theorem tendsto_logi_atBot :
    Tendsto (fun s : ℝ => Real.log (1 + Real.exp s)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => 1 + Real.exp s) atBot (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add Real.tendsto_exp_atBot
  rw [add_zero] at h1
  have h2 := ((Real.continuousAt_log one_ne_zero).tendsto).comp h1
  rwa [Real.log_one] at h2

/-- `u ↦ exp (-u) / (1 + exp (-u))` has a tight exponential tail with all constants `1`. -/
private theorem hasTightExpTail_sigmoid :
    HasTightExpTail (fun u => Real.exp (-u) / (1 + Real.exp (-u))) 1 1 1 1 1 1 := by
  refine ⟨one_pos, one_pos, one_pos, one_pos, one_pos, one_pos, fun u _ => ?_, fun u _ => ?_⟩
  · have hx := Real.exp_pos (-u)
    have h1 : 0 < 1 + Real.exp (-u) := by linarith
    simp only [one_mul]
    rw [div_le_iff₀ h1]
    nlinarith [mul_pos hx hx, mul_pos (mul_pos hx hx) hx]
  · have hx := Real.exp_pos (-u)
    have h1 : 0 < 1 + Real.exp (-u) := by linarith
    simp only [one_mul]
    rw [le_div_iff₀ h1]
    nlinarith [mul_pos hx hx, mul_pos (mul_pos hx hx) hx]

/-- The logistic loss is in the class, with `β = 1/4` and all tail constants `1`. -/
theorem isSmoothTailLoss_logistic :
    IsSmoothTailLoss (fun s => Real.log (1 + Real.exp s))
      (fun s => Real.exp s / (1 + Real.exp s)) (1 / 4) 1 1 1 1 1 1 where
  hasDeriv s := ((Real.hasDerivAt_exp s).const_add 1).log (one_add_exp_pos s).ne'
  pos s := logi_pos s
  deriv_pos s := sigm_pos s
  tendsto_zero := tendsto_logi_atBot
  smooth s δ := by
    have h := logi_le_add_sq s (s + δ)
    have e : s + δ - s = δ := by ring
    rw [e] at h
    change logi (s + δ) ≤ logi s + sigm s * δ + 1 / 4 / 2 * δ ^ 2
    nlinarith [h]
  deriv_lower S := ⟨Real.exp S / (1 + Real.exp S), sigm_pos S, fun _ hs => sigm_mono hs⟩
  tail := hasTightExpTail_sigmoid

/-- Logistic regression on separable data: with a step `η > 0` such that `η L < 8`, gradient
descent converges in direction to the max-margin direction. -/
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} [NeZero n] (z : Fin n → V) (hsep : Separable z) {L : ℝ}
    (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2) (w₀ : V) {η : ℝ}
    (hη : 0 < η) (hηL : η * L < 8) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) :
    Tendsto (fun t => ‖gdGenFrom (fun s => Real.exp s / (1 + Real.exp s)) z η w₀ t‖⁻¹ •
      gdGenFrom (fun s => Real.exp s / (1 + Real.exp s)) z η w₀ t) atTop (𝓝 u₀) :=
  (eventually_ne_zero_and_tendsto_normalize_gdGenFrom z isSmoothTailLoss_logistic hsep hL w₀
    hη (by linarith) hu₀).2.2

end CSLibExtTest.MachineLearning.ImplicitBias

end
