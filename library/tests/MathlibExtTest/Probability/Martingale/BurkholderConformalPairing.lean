/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderConformalPairing

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderConformalPairing`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderConformalPairing

open MathlibExt.Probability.Martingale.BurkholderConformal ComplexConjugate

/-- Two steps: the average over the 16 histories is the normalised sum. -/
example (f : List (Fin 4) → ℝ) :
    pathAvg 2 f = (∑ σ ∈ histories 2, f σ) / 16 := by
  rw [pathAvg_eq_sum]; norm_num

/-- Cauchy–Schwarz against the constant `1`: `(E f)² ≤ E f²`. -/
example (n : ℕ) (f : List (Fin 4) → ℝ) :
    pathAvg n f ^ 2 ≤ pathAvg n (fun σ => f σ ^ 2) := by
  have := pathAvg_mul_sq_le n f (fun _ => 1)
  simpa [pathAvg_const] using this

/-- At `p = 3` (conjugate `3/2`), with `|x₀|, |X| ≤ 1`, amplitudes `≤ 1`, squared amplitude
`≤ 4`, `|G| ≤ 1`, time `T = 1`: the unstopped pairing obeys the BJ constant `(p - 1) = 2`. -/
example : ∃ δ > 0, ∀ (S : ConfScheme) (x₀ : ℂ) (h : ℝ), |h| ≤ δ → ‖x₀‖ ≤ 1 →
    (∀ σ, ‖S.α σ‖ + ‖S.β σ‖ + ‖S.γ σ‖ ≤ 1 ∧ ‖S.κ σ‖ * ‖S.α σ‖ ≤ 1 ∧
      3 * ‖S.κ σ‖ ^ 2 ≤ 2 * (3 - 1)) →
    (∀ σ, S.ampSq σ ≤ 4) → (∀ σ, ‖(S.pos h (x₀, 0) σ).1‖ ≤ 1) →
    ∀ G : List (Fin 4) → ℂ, (∀ σ, ‖G σ‖ ≤ 1) → ∀ N : ℕ, N * h ^ 2 = 1 →
      |pathAvg N (fun σ => ((S.pos h (x₀, 0) σ).2 * conj (G σ)).re)| ≤
        ((3 - 1) ^ (3 : ℝ) * pathAvg N (fun σ => ‖(S.pos h (x₀, 0) σ).1‖ ^ (3 : ℝ)) +
            1 / 100) ^ (1 / (3 : ℝ)) *
          pathAvg N (fun σ => ‖G σ‖ ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) + 1 / 100 :=
  abs_pathAvg_pairing_le (p := 3) (q := 3 / 2) (by norm_num)
    ((Real.holderConjugate_iff_eq_conjExponent (by norm_num)).mpr (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.mem_histories' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.mem_histories

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_eq_sum

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_nonneg

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_sub

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.abs_pathAvg_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.abs_pathAvg_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_mul_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_mul_sq_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_mul_le_holder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_mul_le_holder

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.abs_pathAvg_le_mul_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.abs_pathAvg_le_mul_sqrt

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_snd_sub_le_sqrt_sqDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_snd_sub_le_sqrt_sqDist

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_fst_sub_le_sqrt_sqDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_fst_sub_le_sqrt_sqDist

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sqDist_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sqDist_nonneg

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.abs_pathAvg_pairing_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.abs_pathAvg_pairing_sub_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.rpow_sub_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.rpow_sub_rpow_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.abs_rpow_sub_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.abs_rpow_sub_rpow_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_stopped_fst_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_stopped_fst_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_rpow_stopped_fst_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_rpow_stopped_fst_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.abs_pathAvg_re_mul_conj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.abs_pathAvg_re_mul_conj_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.mul_le_of_le_div_add_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.mul_le_of_le_div_add_one

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.abs_pathAvg_pairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.abs_pathAvg_pairing_le

end MathlibExtTest.BurkholderConformalPairing
