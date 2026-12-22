/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderConformalBeurling

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderConformalBeurling`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderConformalBeurling

open MathlibExt.Probability.Martingale.BurkholderConformal ComplexConjugate

/-- One step east from `z`: `f(z + h) = (Af)(z) + h (a + b + c)`. -/
example (h : ℝ) (hh : h ≠ 0) (f : ℂ → ℂ) (z : ℂ) :
    f (z + h * stepDir 0) =
      latAvg h f z + h * (modeA h f z + modeB h f z + modeC h f z) := by
  rw [latAvg_add_stepH hh f z 0]
  simp [stepH, stepDir]

/-- After all `N` steps the `X`-coordinate is `f` at the walk's endpoint. -/
example (h : ℝ) (hh : h ≠ 0) (f : ℂ → ℂ) (κ z : ℂ) (σ : List (Fin 4)) (hσ : σ.length = 3) :
    ((beurScheme h 3 f κ z).pos h (heatIt h f 3 z, 0) σ).1 = f (walkPt h z σ) :=
  pos_fst_beurScheme_length hh 3 f κ z σ hσ

/-- At `p = 3`, `|κ|² = 4/3` (the sharp `2(p-1)/p`), `|f|, |g| ≤ 1`, `f` 1-Lipschitz, `T = 1`. -/
example : ∃ δ > 0, ∀ f g : ℂ → ℂ, (∀ w, ‖f w‖ ≤ 1) → (∀ w w', ‖f w - f w'‖ ≤ 1 * ‖w - w'‖) →
    (∀ w, ‖g w‖ ≤ 1) → ∀ h : ℝ, h ≠ 0 → |h| ≤ δ → ∀ N : ℕ, N * h ^ 2 = 1 → ∀ z : ℂ,
      |pathAvg N (fun σ => (((beurScheme h N f (2 / √3 : ℝ) z).pos h (heatIt h f N z, 0) σ).2 *
          conj (g (walkPt h z σ))).re)| ≤
        ((3 - 1) ^ (3 : ℝ) * pathAvg N (fun σ => ‖f (walkPt h z σ)‖ ^ (3 : ℝ)) + 1 / 100) ^
            (1 / (3 : ℝ)) *
          pathAvg N (fun σ => ‖g (walkPt h z σ)‖ ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) + 1 / 100 :=
  beurScheme_pairing_le (p := 3) (q := 3 / 2) (by norm_num)
    ((Real.holderConjugate_iff_eq_conjExponent (by norm_num)).mpr (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num)
    (by norm_num)


/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.latAvg_add_stepH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.latAvg_add_stepH

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_heatIt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_heatIt_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.lipschitz_heatIt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.lipschitz_heatIt

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_mode_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_mode_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_modeA_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_modeA_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_modeB_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_modeB_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_modeC_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_modeC_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pos_fst_beurScheme' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pos_fst_beurScheme

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pos_fst_beurScheme_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pos_fst_beurScheme_length

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_pos_fst_beurScheme_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_pos_fst_beurScheme_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.beurScheme_amp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.beurScheme_amp

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.beurScheme_ampSq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.beurScheme_ampSq_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_congr

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.beurScheme_pairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.beurScheme_pairing_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.avg_stepK_mul_conj_stepH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.avg_stepK_mul_conj_stepH

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.avg_re_pair_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.avg_re_pair_step

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_pair_beurScheme' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_pair_beurScheme

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_pair_beurScheme_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_pair_beurScheme_final

end MathlibExtTest.BurkholderConformalBeurling
