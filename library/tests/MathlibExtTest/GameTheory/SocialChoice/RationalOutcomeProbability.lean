/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.QuantitativeArrow.Basic
import MathlibExt.GameTheory.SocialChoice.RationalOutcomeProbability
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for the probability of a rational outcome for low-influence rules
-/

namespace MathlibExtTest.GameTheory.SocialChoice.RationalOutcomeProbability

open BooleanCube Real
open MathlibExt.GameTheory.SocialChoice.QuantitativeArrow
open scoped BigOperators

-- For an odd rule the outcome is rational exactly when a ranking gives all three preferences.
example {n : ℕ} (f : BoolCube n → Bool) (hodd : ∀ x, f (fun i => !x i) = !f x)
    (profile : Fin n → Equiv.Perm (Fin 3)) :
    let ab := f (fun i => decide (profile i 0 < profile i 1))
    let bc := f (fun i => decide (profile i 1 < profile i 2))
    let ca := f (fun i => decide (profile i 2 < profile i 0))
    ¬(ab = bc ∧ bc = ca) ↔
      TransitiveOutcome (k := 3) fun p => f fun i => rankingOutcome (profile i) p := by
  have ca : f (fun i => decide (profile i 2 < profile i 0)) =
      !f (fun i => decide (profile i 0 < profile i 2)) := by
    rw [← hodd]
    congr 1
    funext i
    have h : profile i 0 ≠ profile i 2 := (profile i).injective.ne (by decide)
    rcases h.lt_or_gt with h | h <;> simp [h, h.le]
  have outcome (o : SocialOutcome 3) : TransitiveOutcome o ↔
      ¬(o ⟨(0, 1), by decide⟩ = o ⟨(1, 2), by decide⟩ ∧
        o ⟨(1, 2), by decide⟩ = !o ⟨(0, 2), by decide⟩) := by
    unfold TransitiveOutcome
    decide +revert
  simp only [ca, outcome]
  rfl

-- The constant of the bound is `0.9123` to four decimal places.
private theorem constant_bounds :
    0.91225 < 3 / 4 + 3 / (2 * π) * arcsin (1 / 3) ∧
      3 / 4 + 3 / (2 * π) * arcsin (1 / 3) < 0.91235 := by
  have lower : 0.33982 < arcsin (1 / 3) := by
    rw [lt_arcsin_iff_sin_lt ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩ (by norm_num)]
    have h := (abs_le.mp (sin_bound (x := 0.33982) (by norm_num [abs_of_pos]))).2
    rw [abs_of_pos (by norm_num)] at h
    norm_num at h ⊢
    linarith
  have upper : arcsin (1 / 3) < 0.34 := by
    rw [arcsin_lt_iff_lt_sin (by norm_num) ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩]
    have h := sin_gt_sub_cube (x := 0.34) (by norm_num)
    norm_num at h ⊢
    linarith
  rw [div_mul_eq_mul_div, ← sub_lt_iff_lt_add', ← lt_sub_iff_add_lt', lt_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  constructor <;> linarith [pi_gt_d4, pi_lt_d4]

-- Low influences force a cycle: some profile has one, as the bound is below `1`.
example : ∃ τ : ℝ, 0 < τ ∧ ∀ (n : ℕ) (f : BoolCube n → Bool), (∀ x, f (fun i => !x i) = !f x) →
    (∀ i, (𝔼 x, if f (flipCoord x i) ≠ f x then (1 : ℝ) else 0) ≤ τ) →
      ∃ profile : Fin n → Equiv.Perm (Fin 3),
        f (fun i => decide (profile i 0 < profile i 1)) =
          f (fun i => decide (profile i 1 < profile i 2)) ∧
        f (fun i => decide (profile i 1 < profile i 2)) =
          f (fun i => decide (profile i 2 < profile i 0)) := by
  obtain ⟨τ, hτ, h⟩ := probability_rational_outcome_le (ε := 0.05) (by norm_num)
  refine ⟨τ, hτ, fun n f hodd hflip => ?_⟩
  obtain ⟨influence, bound⟩ := h n f hodd
  by_contra acyclic
  rw [not_exists] at acyclic
  have certain := bound fun i => (influence i).trans_le (hflip i)
  simp only [acyclic, not_false_eq_true, ↓reduceIte, Fintype.expect_const] at certain
  linarith [constant_bounds.2]

-- The influences have to be small: when one voter decides alone, no profile gives a cycle.
example : (𝔼 profile : Fin 1 → Equiv.Perm (Fin 3),
    let f := fun x : BoolCube 1 => x 0
    let ab := f (fun i => decide (profile i 0 < profile i 1))
    let bc := f (fun i => decide (profile i 1 < profile i 2))
    let ca := f (fun i => decide (profile i 2 < profile i 0))
    if ¬(ab = bc ∧ bc = ca) then (1 : ℝ) else 0) = 1 := by
  have ranking (r : Equiv.Perm (Fin 3)) : ¬(decide (r 0 < r 1) = decide (r 1 < r 2) ∧
      decide (r 1 < r 2) = decide (r 2 < r 0)) := by
    decide +revert
  simp only [ranking, not_false_eq_true, ↓reduceIte, Fintype.expect_const]

#print axioms probability_rational_outcome_le

end MathlibExtTest.GameTheory.SocialChoice.RationalOutcomeProbability
