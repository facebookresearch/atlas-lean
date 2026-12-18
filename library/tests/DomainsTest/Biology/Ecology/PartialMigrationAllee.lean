/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PartialMigrationAllee
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Tests for the partial migration model with a migrant Allee effect, on an instance of the
source's family `f_M(z) = a z/(1 + z)²`, `f_N(z) = b/(1 + c z)`: `f_M(z) = 9z/(1 + z)²` (mode
`C₀ = 1`, `f_M < 1` on `(0, 1/10)`), `f_N(z) = 8/(1 + z)` and `s_M = s_N = p = q = 1/2`. The
carrying capacities are `x̃_N = 3` and `x̂_M = 2`, the extinction threshold is `φ₁ = 3/4`, and
`φ* = 1/5` with `x*(φ*) = (20/3, 2/3, 8/3)`. -/

open Set Function MathlibExt.Dynamics.FixedPointStability
open Domains.Biology.Ecology.PartialMigrationAllee

namespace DomainsTest.Biology.Ecology.PartialMigrationAllee

/-- The instance `f_M(z) = 9z/(1 + z)²`, `f_N(z) = 8/(1 + z)`, `s_M = s_N = p = q = 1/2`. -/
noncomputable def M₀ : Model where
  fM z := 9 * z / (1 + z) ^ 2
  fN z := 8 / (1 + z)
  sM := 1 / 2
  sN := 1 / 2
  p := 1 / 2
  q := 1 / 2

private theorem hasDerivAt_fM {z : ℝ} (hz : 0 < z) :
    HasDerivAt M₀.fM ((9 * (1 + z) ^ 2 - 9 * z * (2 * (1 + z))) / ((1 + z) ^ 2) ^ 2) z := by
  have h1 : HasDerivAt (fun z : ℝ => 9 * z) 9 z := by
    simpa using (hasDerivAt_id z).const_mul (9 : ℝ)
  have h2 : HasDerivAt (fun z : ℝ => (1 + z) ^ 2) (2 * (1 + z)) z := by
    simpa using HasDerivAt.fun_pow ((hasDerivAt_id z).const_add 1) 2
  change HasDerivAt (fun y : ℝ => 9 * y / (1 + y) ^ 2) _ z
  exact h1.div h2 (pow_pos (by linarith) 2).ne'

private theorem assumptions : M₀.Assumptions 1 (1 / 10) 3 2 where
  sM_nonneg := by norm_num [M₀]
  sM_le_one := by norm_num [M₀]
  sN_nonneg := by norm_num [M₀]
  sN_le_one := by norm_num [M₀]
  p_pos := by norm_num [M₀]
  p_lt_one := by norm_num [M₀]
  q_pos := by norm_num [M₀]
  q_lt_one := by norm_num [M₀]
  fM_continuousOn := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    have : (0 : ℝ) ≤ z := hz
    exact (pow_pos (by linarith) 2).ne'
  fM_differentiableOn := by
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    have : (0 : ℝ) < z := hz
    exact (pow_pos (by linarith) 2).ne'
  C₀_pos := one_pos
  fM_strictMonoOn := by
    intro a ha b hb hab
    simp only [M₀]
    have ha0 : 0 ≤ a := ha.1
    have hb1 : b ≤ 1 := hb.2
    rw [div_lt_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)]
    have hab' : a * b < 1 := by nlinarith
    nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 hab')]
  fM_strictAntiOn := by
    intro a ha b hb hab
    simp only [M₀]
    have ha1 : 1 ≤ a := ha
    rw [div_lt_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)]
    have hab' : 1 < a * b := by nlinarith
    nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 hab')]
  deriv_fM_ne_zero := by
    intro z hz hz1
    rw [(hasDerivAt_fM hz).deriv]
    have hne : (1 + z) * (1 - z) ≠ 0 :=
      mul_ne_zero (by linarith) (sub_ne_zero.2 (Ne.symm hz1))
    refine div_ne_zero ?_ (pow_pos (pow_pos (by linarith) 2) 2).ne'
    intro h0
    apply hne
    linear_combination h0 / 9
  A_pos := by norm_num
  fM_lt_one := by
    intro z hz
    simp only [M₀]
    rw [div_lt_one (pow_pos (by linarith [hz.1]) 2)]
    nlinarith [hz.1, hz.2]
  one_lt_sM_mul_fM := by norm_num [M₀]
  monotoneOn_mul_fM := by
    intro a ha b hb hab
    simp only [M₀]
    have ha0 : (0 : ℝ) ≤ a := ha
    have hb0 : (0 : ℝ) ≤ b := hb
    rw [mul_div_assoc', mul_div_assoc',
      div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)]
    have h1 : a * (1 + b) ≤ b * (1 + a) := by nlinarith
    have h0 : 0 ≤ a * (1 + b) := mul_nonneg ha0 (by linarith)
    nlinarith [mul_le_mul h1 h1 h0 (mul_nonneg hb0 (by linarith : (0 : ℝ) ≤ 1 + a))]
  fN_continuousOn := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun z hz => ?_
    have : (0 : ℝ) ≤ z := hz
    exact (by linarith : (0 : ℝ) < 1 + z).ne'
  fN_differentiableOn := by
    refine DifferentiableOn.div (differentiableOn_const _) (by fun_prop) fun z hz => ?_
    have : (0 : ℝ) < z := hz
    exact (by linarith : (0 : ℝ) < 1 + z).ne'
  fN_strictAntiOn := by
    intro a ha b hb hab
    simp only [M₀]
    have ha0 : (0 : ℝ) ≤ a := ha
    exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  monotoneOn_mul_fN := by
    intro a ha b hb hab
    simp only [M₀]
    have ha0 : (0 : ℝ) ≤ a := ha
    have hb0 : (0 : ℝ) ≤ b := hb
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  one_lt_sN_mul_fN := by norm_num [M₀]
  sN_mul_fN_KN := by norm_num [M₀]
  sM_mul_fM_KM := by norm_num [M₀]
  C₀_lt_KM := by norm_num
  C₀_lt_p_mul_KN := by norm_num [M₀]

private theorem hq : M₀.q * 2 < 3 := by norm_num [M₀]

private theorem hp : M₀.p * 3 < 2 := by norm_num [M₀]

/-- The extinction threshold is `φ₁ = (1 - 4)/(0 - 4) = 3/4`. -/
theorem extinctionThreshold_M₀ : M₀.extinctionThreshold = 3 / 4 := by
  norm_num [Model.extinctionThreshold, M₀]

/-- The evolutionarily stable fraction is `φ* = (1/4)/(1/4 + 1) = 1/5`. -/
theorem essFraction_M₀ : M₀.essFraction 2 3 = 1 / 5 := by
  norm_num [Model.essFraction, M₀]

/-- The eco-evolutionary equilibrium state is `x*(φ*) = (20/3, 2/3, 8/3)`. -/
theorem essState_M₀ : M₀.essState 2 3 = ![20 / 3, 2 / 3, 8 / 3] := by
  ext i; fin_cases i <;> norm_num [Model.essState, M₀]

/-- Below the threshold (`φ = 1/2 < 3/4`) the extinction state is unstable. -/
example : ¬ IsLyapunovStableOn (M₀.ecoMap (1 / 2)) (Ici 0) 0 :=
  (Model.extinction_threshold_and_evolutionarily_stable_fraction assumptions).1.2.1 _
    ⟨by norm_num, by rw [extinctionThreshold_M₀]; norm_num⟩

/-- Above the threshold (`φ = 9/10 > 3/4`) the extinction state is locally asymptotically stable,
and so is a nonzero state: the population is bistable. -/
example : IsLocallyAsymptoticallyStableOn (M₀.ecoMap (9 / 10)) (Ici 0) 0 ∧
    ∃ x ∈ Ici (0 : Fin 3 → ℝ), x ≠ 0 ∧ IsFixedPt (M₀.ecoMap (9 / 10)) x ∧
      IsLocallyAsymptoticallyStableOn (M₀.ecoMap (9 / 10)) (Ici 0) x :=
  (Model.extinction_threshold_and_evolutionarily_stable_fraction assumptions).1.2.2 _
    ⟨by rw [extinctionThreshold_M₀]; norm_num, by norm_num⟩

/-- `φ* = 1/5` is the unique ideal free fraction. -/
example (φ : ℝ) : M₀.IsIdealFree φ ↔ φ = 1 / 5 := by
  rw [← essFraction_M₀]
  exact ((Model.extinction_threshold_and_evolutionarily_stable_fraction assumptions).2 hq
    hp).2.2.2.2.2.2 φ

/-- `φ = 1/2` is not evolutionarily stable. -/
example : ¬ M₀.IsEvolutionarilyStable (1 / 2) := fun hess => by
  have := ((Model.extinction_threshold_and_evolutionarily_stable_fraction assumptions).2 hq
    hp).2.2.2.2.2.1 _ hess
  rw [essFraction_M₀] at this
  norm_num at this

/-- At `φ* = 1/5`, `Q_{φ*} > 1` on `(0, C₀ / d₁(φ*)) = (0, 10/3)`, so the root condition holds
and `(20/3, 2/3, 8/3)` is the only positive state that is Lyapunov stable for the ecological
map. -/
example (y : Fin 3 → ℝ) (hy : ∀ i, 0 < y i)
    (hst : IsLyapunovStableOn (M₀.ecoMap (1 / 5)) (Ici 0) y) : y = ![20 / 3, 2 / 3, 8 / 3] := by
  have hd₁ : M₀.d₁ (1 / 5) = 3 / 10 := by norm_num [Model.d₁, M₀]
  have hQ : ∀ x ∈ Ioo (0 : ℝ) (1 / M₀.d₁ (1 / 5)), 1 < M₀.Q (1 / 5) x := by
    intro x hx
    rw [hd₁] at hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 10 / 3 := by have := hx.2; norm_num at this; linarith
    simp only [Model.Q, Model.d₁, Model.d₂, M₀]
    have hfM : 0 ≤ 9 * ((1 / 5 * (1 / 2) + 1 / 2 * (1 - 1 / 5) * (1 / 2)) * x) /
        (1 + (1 / 5 * (1 / 2) + 1 / 2 * (1 - 1 / 5) * (1 / 2)) * x) ^ 2 :=
      div_nonneg (by nlinarith) (sq_nonneg _)
    have hfN : 16 / 5 < 8 / (1 + (1 / 2 * (1 / 5) * (1 / 2) + (1 - 1 / 5) * (1 / 2)) * x) := by
      rw [lt_div_iff₀ (by nlinarith)]; nlinarith
    nlinarith
  have hH3 : ∀ x ∈ Ioo 0 (1 / M₀.d₁ (M₀.essFraction 2 3)),
      ∀ z ∈ Ioo 0 (1 / M₀.d₁ (M₀.essFraction 2 3)),
      M₀.Q (M₀.essFraction 2 3) x = 1 → M₀.Q (M₀.essFraction 2 3) z = 1 → x = z := by
    rw [essFraction_M₀]
    intro x hx z _ hQx _
    exact absurd hQx (hQ x hx).ne'
  have := ((Model.extinction_threshold_and_evolutionarily_stable_fraction assumptions).2 hq
    hp).2.2.2.2.1 hH3 y hy (by rwa [essFraction_M₀])
  rwa [essState_M₀] at this

/-- The source's (H2) does not give a resident carrying capacity: with `s_N = 1`, the fertility
`f_N(z) = 2 + 1/(1 + z)` is positive, has negative derivative, `z f_N(z)` has positive derivative
and `s_N f_N(0) = 3 > 1` on `[0, ∞)`, yet `s_N f_N(z) ≠ 1` for every `z ≥ 0`. -/
example (z : ℝ) (hz : 0 ≤ z) :
    0 < 2 + (1 + z)⁻¹ ∧
    HasDerivAt (fun w : ℝ => 2 + (1 + w)⁻¹) (-((1 + z) ^ 2)⁻¹) z ∧ -((1 + z) ^ 2)⁻¹ < 0 ∧
    HasDerivAt (fun w : ℝ => w * (2 + (1 + w)⁻¹)) (2 + ((1 + z) ^ 2)⁻¹) z ∧
    0 < 2 + ((1 + z) ^ 2)⁻¹ ∧ 1 < 1 * (2 + (1 + (0 : ℝ))⁻¹) ∧ 1 * (2 + (1 + z)⁻¹) ≠ 1 := by
  have h1 : (0 : ℝ) < 1 + z := by linarith
  have hinv : 0 < (1 + z)⁻¹ := inv_pos.2 h1
  have hsq : 0 < ((1 + z) ^ 2)⁻¹ := inv_pos.2 (pow_pos h1 2)
  -- `w ↦ 2 + (1 + w)⁻¹` is the inverse shifted by `1`, plus `2`
  have hlin : HasDerivAt (fun w : ℝ => w + 1) 1 z := (hasDerivAt_id z).add_const 1
  have hinvd := (hasDerivAt_inv (x := z + 1) (by linarith)).comp z hlin
  have hd : HasDerivAt (fun w : ℝ => 2 + (1 + w)⁻¹) (-((1 + z) ^ 2)⁻¹) z := by
    have hfun : (fun w : ℝ => 2 + (1 + w)⁻¹) =
        fun w => ((fun y : ℝ => y⁻¹) ∘ fun w : ℝ => w + 1) w + 2 := by
      funext w; simp only [Function.comp_apply]; ring
    rw [hfun]
    exact HasDerivAt.congr_deriv (HasDerivAt.add_const 2 hinvd) (by ring)
  have e : (fun w : ℝ => w * (2 + (1 + w)⁻¹)) = id * fun w : ℝ => 2 + (1 + w)⁻¹ := by
    funext w; simp
  refine ⟨by positivity, hd, neg_neg_of_pos hsq, ?_, by linarith, by norm_num, by linarith⟩
  rw [e]
  convert (hasDerivAt_id z).mul hd using 1
  simp only [id]
  field_simp
  ring

end DomainsTest.Biology.Ecology.PartialMigrationAllee
