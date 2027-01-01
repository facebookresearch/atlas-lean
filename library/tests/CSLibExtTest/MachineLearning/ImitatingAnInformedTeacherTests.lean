/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.ImitatingAnInformedTeacher
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for imitating a teacher who sees more

* A teacher that does not use the hidden value: imitation loses nothing.
* An observation of probability `0`: the averaged teacher is `0` there, and the identity of the loss
  holds.
* The doors with `k = 2, 3, 4` and `c = 1/4`: the imitator has the values `0`, `-1/3`, `-1/2`,
  looking has `3/4`, and the imitator is below opening no door for `k = 3, 4`.
-/

open Finset
open Cslib.MachineLearning.ImitatingAnInformedTeacher

namespace CSLibExtTest.MachineLearning.ImitatingAnInformedTeacher

/-! ### A teacher that does not use the hidden value -/

-- Whatever the joint law, the reward and the teacher's choices, if the teacher ignores the hidden
-- value then the averaged teacher has the teacher's value.
example (p : Bool → Bool → ℝ) (hp : ∀ o z, 0 ≤ p o z) (S : Bool → Bool → ℝ)
    (r : Bool → Bool → Bool → ℝ) :
    value p r (fun o _ ↦ meanTeacher p (fun o _ ↦ S o) o) = value p r fun o _ ↦ S o :=
  (value_sub_value_meanTeacher hp (fun o _ ↦ S o) r).2.1 fun _ _ _ _ ↦ rfl

/-! ### An observation of probability `0` -/

-- The observation `false` has probability `0`; the hidden value is a fair bit at `true`.
private noncomputable def p₀ : Bool → Bool → ℝ := fun o _ ↦ if o then 1 / 2 else 0

private theorem p₀_nonneg (o z : Bool) : 0 ≤ p₀ o z := by
  unfold p₀
  split_ifs <;> norm_num

-- The teacher copies the hidden bit.
private noncomputable def T₀ : Bool → Bool → Bool → ℝ := fun _ z a ↦ if a = z then 1 else 0

private theorem T₀_nonneg (o z a : Bool) : 0 ≤ T₀ o z a := by
  unfold T₀
  split_ifs <;> norm_num

private theorem T₀_sum (o z : Bool) : ∑ a, T₀ o z a = 1 := by
  cases z <;> simp [T₀]

-- The averaged teacher is a fair bit at `true` and `0` at the observation of probability `0`.
example (a : Bool) : meanTeacher p₀ T₀ true a = 1 / 2 ∧ meanTeacher p₀ T₀ false a = 0 := by
  constructor
  · cases a <;> simp [meanTeacher, p₀, T₀]
  · simp [meanTeacher, p₀]

-- A student that is uniform at `true` and anything at `false` has the least log-loss.
example (π : Bool → Bool → ℝ) (h0 : ∀ o a, 0 ≤ π o a) (h1 : ∀ o, ∑ a, π o a = 1)
    (htrue : π true = fun _ ↦ 1 / 2) :
    imitationLoss p₀ T₀ π = imitationLoss p₀ T₀ (meanTeacher p₀ T₀) := by
  obtain ⟨-, -, H⟩ := imitationLoss_meanTeacher_le p₀_nonneg T₀_nonneg T₀_sum
  have hpos : ∀ o a, 0 < ∑ z, p₀ o z * T₀ o z a → 0 < π o a := by
    intro o a h
    cases o
    · simp [p₀] at h
    · rw [htrue]
      norm_num
  refine (H π h0 h1 hpos).2.2.2 fun o ho ↦ ?_
  cases o
  · simp [p₀] at ho
  · rw [htrue]
    funext a
    cases a <;> simp [meanTeacher, p₀, T₀]

/-! ### The doors -/

-- The imitator's values for `k = 2, 3, 4` doors, looking's value for `c = 1/4`, and the comparison
-- with opening no door.
example :
    let p : (k : ℕ) → Unit → Fin k → ℝ := fun k _ _ ↦ 1 / k
    let T : (k : ℕ) → Unit → Fin k → Fin k ⊕ Bool → ℝ := fun _ _ z a ↦
      if a = .inl z then 1 else 0
    let r : (k : ℕ) → Unit → Fin k → Fin k ⊕ Bool → ℝ := fun _ _ z a ↦
      match a with
      | .inl i => if i = z then 1 else -1
      | .inr false => 0
      | .inr true => 1 - 1 / 4
    let V : (k : ℕ) → (Unit → Fin k ⊕ Bool → ℝ) → ℝ := fun k π ↦
      value (p k) (r k) fun o _ ↦ π o
    V 2 (meanTeacher (p 2) (T 2)) = 0 ∧ V 3 (meanTeacher (p 3) (T 3)) = -1 / 3 ∧
      V 4 (meanTeacher (p 4) (T 4)) = -1 / 2 ∧
      V 4 (fun _ a ↦ if a = .inr true then 1 else 0) = 3 / 4 ∧
      V 3 (meanTeacher (p 3) (T 3)) < V 3 (fun _ a ↦ if a = .inr false then 1 else 0) ∧
      V 4 (meanTeacher (p 4) (T 4)) < V 4 (fun _ a ↦ if a = .inr false then 1 else 0) := by
  intro p T r V
  obtain ⟨-, -, hV, -, -, hS⟩ := imitation_of_doors_teacher (c := 1 / 4) (by norm_num) (by norm_num)
  have h2 := hV 2 le_rfl
  have h3 := hV 3 (by norm_num)
  have h4 := hV 4 (by norm_num)
  have hl4 := (hS 4 (by norm_num)).2.1
  have hn3 := (hS 3 (by norm_num)).1
  have hn4 := (hS 4 (by norm_num)).1
  change V 2 _ = _ at h2
  change V 3 _ = _ at h3 hn3
  change V 4 _ = _ at h4 hl4 hn4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2]; norm_num
  · rw [h3]; norm_num
  · rw [h4]; norm_num
  · rw [hl4]; norm_num
  · rw [h3, hn3]; norm_num
  · rw [h4, hn4]; norm_num

end CSLibExtTest.MachineLearning.ImitatingAnInformedTeacher
