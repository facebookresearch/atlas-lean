/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderConformalNearFar

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderConformalNearFar`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderConformalNearFar

open MathlibExt.Probability.Martingale.BurkholderConformal ComplexConjugate MeasureTheory

/-- The walk is a translate of the walk from `0`. -/
example (h : ℝ) (z : ℂ) : walkPt h z [0, 1, 2] = z + walkPt h 0 [0, 1, 2] := walkPt_eq_add h z _

/-- With no steps the displacement second moment is `0 ≤ 0`. -/
example (h : ℝ) : pathAvg 0 (fun σ => ‖walkPt h 0 σ‖ ^ 2) ≤ (0 : ℕ) * h ^ 2 :=
  pathAvg_sq_walkPt_le h 0

/-- The integrated bound at `p = q = 2` with transform constant `κ = 1` (`2 · 1 ≤ 2 · 1`). -/
example {L M K S T F₂ η : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hF₂ : 0 ≤ F₂) (hη : 0 < η) :
    ∃ δ > 0, ∀ f g : ℂ → ℂ, (∀ w, ‖f w‖ ≤ M) → (∀ w w', ‖f w - f w'‖ ≤ L * ‖w - w'‖) →
      Integrable (fun w => ‖f w‖ ^ (2 : ℝ)) → Integrable (fun w => ‖f w‖ ^ 2) →
      ∫ w, ‖f w‖ ^ 2 ≤ F₂ → Continuous g → (∀ w, ‖g w‖ ≤ K) → (∀ w, S < ‖w‖ → g w = 0) →
      ∀ h : ℝ, h ≠ 0 → |h| ≤ δ → ∀ N : ℕ, N * h ^ 2 = T →
        |∫ z, pathAvg N (fun σ => (((beurScheme h N f 1 z).pos h (heatIt h f N z, 0) σ).2 *
            conj (g (walkPt h z σ))).re)| ≤
          ((2 - 1) ^ (2 : ℝ) * (∫ w, ‖f w‖ ^ (2 : ℝ)) + η) ^ (1 / (2 : ℝ)) *
            (∫ w, ‖g w‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) + η :=
  beurScheme_integral_pairing_le le_rfl Real.HolderConjugate.two_two hL hM hK hT hF₂
    (by norm_num) hη

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.walkPt_eq_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.walkPt_eq_add

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_sq_walkPt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_sq_walkPt_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.pathAvg_sq_snd_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.pathAvg_sq_snd_sub_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_sq_snd_beurScheme_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_sq_snd_beurScheme_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.continuous_rAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.continuous_rAvg

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.continuous_pathAvg_walkPt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.continuous_pathAvg_walkPt

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.integrable_pathAvg_walkPt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.integrable_pathAvg_walkPt

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.integral_rpow_mul_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.integral_rpow_mul_rpow_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.setIntegral_pathAvg_far_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.setIntegral_pathAvg_far_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.beurScheme_integral_pairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.beurScheme_integral_pairing_le

end MathlibExtTest.BurkholderConformalNearFar
