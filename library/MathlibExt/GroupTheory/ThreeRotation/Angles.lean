/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing half-angles for three rotations

Choose a power of a rotation of prime order so that raising its quaternion lift to a
prescribed exponent puts the half-angle between `π / 3` and `π / 2`, modulo `π`.
-/

open Real

namespace ThreeRotation

private lemma half_residue {p : ℕ} (hp : p.Prime) {e : ℤ} (he : (e : ZMod p) ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ ∃ t : ℤ, e * k - ↑(p / 2 : ℕ) = (p : ℤ) * t := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  let z : ZMod p := (e : ZMod p)⁻¹ * ↑(p / 2)
  have hz : (e : ZMod p) * z.val = ↑(p / 2) := by
    rw [ZMod.natCast_zmod_val]
    unfold z
    rw [← mul_assoc, mul_inv_cancel₀ he, one_mul]
  refine ⟨z.val, Nat.pos_of_ne_zero ?_, z.val_lt, ?_⟩
  · intro h
    rw [h, Nat.cast_zero, mul_zero] at hz
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      ((ZMod.natCast_eq_zero_iff (p / 2) p).mp hz.symm)
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    exact sub_eq_zero.mpr hz

/-- For a prime `p` and an exponent nonzero modulo `p`, there is a half-angle with
positive sine, whose `p`-fold multiple has sine zero, and whose `e`-fold multiple is
in `[π/3, π/2]` modulo `π`, strictly above the lower endpoint unless `p = 3`. -/
public theorem exists_angle {p : ℕ} (hp : p.Prime) {e : ℤ} (he : (e : ZMod p) ≠ 0) :
    ∃ θ a : ℝ, ∃ t : ℤ, 0 < sin θ ∧ sin (p * θ) = 0 ∧
      e * θ = a + t * π ∧ π / 3 ≤ a ∧ a ≤ π / 2 ∧ (p ≠ 3 → π / 3 < a) := by
  obtain ⟨k, hk, hkp, t, ht⟩ := half_residue hp he
  have hp2 := hp.two_le
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have pp' : (p : ℝ) ≠ 0 := pp.ne'
  refine ⟨k * π / p, ↑(p / 2) * π / p, t, sin_pos_of_pos_of_lt_pi (by positivity) ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ pp, mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hkp) pi_pos
  · rw [mul_div_cancel₀ _ pp', sin_nat_mul_pi]
  · have hr := congrArg (fun n : ℤ => (n : ℝ)) ht
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hr
    field_simp
    linarith only [hr]
  · have h : (p : ℝ) ≤ 3 * ↑(p / 2) := by exact_mod_cast (show p ≤ 3 * (p / 2) by omega)
    rw [le_div_iff₀ pp]
    linarith only [mul_le_mul_of_nonneg_right h pi_pos.le]
  · have h : 2 * (↑(p / 2) : ℝ) ≤ p := by exact_mod_cast (show 2 * (p / 2) ≤ p by omega)
    rw [div_le_iff₀ pp]
    linarith only [mul_le_mul_of_nonneg_right h pi_pos.le]
  · intro hn
    have h : (p : ℝ) < 3 * ↑(p / 2) := by exact_mod_cast (show p < 3 * (p / 2) by omega)
    rw [lt_div_iff₀ pp]
    linarith only [mul_lt_mul_of_pos_right h pi_pos]

end ThreeRotation
