/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DiscountedRepeatedGame
import MathlibExt.Analysis.SpecificLimits.DiscountedGeometricSum
import Mathlib.Tactic.NormNum

/-! # Checks for discounted play and the continuity hypothesis -/

namespace MathlibExtTest.GameTheory.DiscountedRepeatedGame

open MathlibExt.GameTheory MathlibExt.GameTheory.DiscountedRepeatedGame MathlibExt.DiscountedSum

private abbrev Actions (_ : Unit) := Bool

private def stage : StrategicGame Unit Actions where
  payoff _ a := if a () then 2 else -1
  strategy_nonempty _ := inferInstance

private def good : Policy Actions := fun _ _ => true
private def bad : Policy Actions := fun _ _ => false

private theorem stage_bound (i : Unit) (a : Joint Actions) : |stage.payoff i a| ≤ 2 := by
  cases e : a () <;> norm_num [stage, e]

private theorem good_value (h : History Actions) {δ : ℝ} (hd : 0 ≤ δ) (h1 : δ < 1) :
    value stage δ good h () = 2 := by
  change (1 - δ) * discountedGeometricSum δ 2 = 2
  rw [discountedGeometricSum_eq (by rwa [abs_of_nonneg hd])]
  field_simp

private theorem bad_value (h : History Actions) {δ : ℝ} (hd : 0 ≤ δ) (h1 : δ < 1) :
    value stage δ bad h () = -1 := by
  change (1 - δ) * discountedGeometricSum δ (-1) = -1
  rw [discountedGeometricSum_eq (by rwa [abs_of_nonneg hd])]
  field_simp

-- Histories are newest first; the policy prescribes the same action at both dates.
example (h : History Actions) : historyAt good h 2 = (fun _ => true) :: (fun _ => true) :: h := rfl

-- Independently check all actions and then invoke the global verification theorem.
example {δ : ℝ} (hd : 0 ≤ δ) (h1 : δ < 1) : IsSubgamePerfect stage δ good := by
  apply (isSubgamePerfect_iff_oneShot stage hd h1 stage_bound good).2
  intro h i a
  cases i
  dsimp only
  rw [good_value _ hd h1, good_value _ hd h1]
  cases a <;> simp [stage] <;> linarith

-- Single-period positive deviation, even starting at a nonempty history. The gain is strict.
example : ¬ IsSubgamePerfect stage (1 / 2) bad := by
  intro hn
  have h := hn.oneShot (by norm_num) (by norm_num) stage_bound [fun _ => false] () true
  dsimp only at h
  rw [bad_value _ (by norm_num) (by norm_num), bad_value _ (by norm_num) (by norm_num)] at h
  norm_num [stage] at h

-- At zero discount the current prescribed action matters and later actions do not.
example : value stage 0 good [] () = 2 ∧ value stage 0 bad [] () = -1 :=
  ⟨good_value [] le_rfl zero_lt_one, bad_value [] le_rfl zero_lt_one⟩

/-- A tail payoff outside the discounted model: earn one precisely when ones occur
arbitrarily late. This is not continuous at the all-zero stream. -/
private noncomputable def tailReward (s : ℕ → Bool) : ℝ := by
  classical
  exact if ∀ n, ∃ t ≥ n, s t = true then 1 else 0

-- No single date change helps, anywhere; the all-ones deviation does. The arbitrary threshold
-- covers every suffix, so this is not only a calculation at the root.
example (n : ℕ) : tailReward (fun t => decide (t = n)) = 0 ∧
    tailReward (fun _ => false) = 0 ∧ tailReward (fun _ => true) = 1 := by
  classical
  have hn : ¬ ∀ k : ℕ, ∃ t ≥ k, decide (t = n) = true := by
    intro h
    obtain ⟨t, ht, he⟩ := h (n + 1)
    have he' : t = n := of_decide_eq_true he
    omega
  have ht : ∀ k : ℕ, ∃ t ≥ k, (fun _ : ℕ => true) t = true := fun k => ⟨k, le_rfl, rfl⟩
  have hf : ¬ ∀ k : ℕ, ∃ t ≥ k, (fun _ : ℕ => false) t = true := by simp
  exact ⟨ite_eq_right hn, ite_eq_right hf, ite_eq_left ht⟩

namespace Investment

private abbrev Acts (_ : Bool) := Bool

private def investment : StrategicGame Bool Acts where
  payoff i a := if i then 0 else (if a true then 5 else 0) - (if a false then 1 else 0)
  strategy_nonempty _ := inferInstance

-- Player false never invests. Player true pays iff player false invested on the previous date.
private def policy : Policy Acts
  | [], _ => false
  | b :: _, i => i && b false

private theorem bounded (i : Bool) (b : Joint Acts) : |investment.payoff i b| ≤ 5 := by
  cases i <;> cases ht : b true <;> cases hf : b false <;> norm_num [investment, ht, hf]

private theorem row_false (h : History Acts) : policy h false = false := by cases h <;> rfl

private theorem no_payment (h : History Acts) (n : ℕ) :
    policy (historyAt policy (policy h :: h) n) true = false := by
  induction n generalizing h with
  | zero => exact row_false h
  | succ n ih => exact ih (policy h :: h)

private theorem value_after_prescription (h : History Acts) :
    value investment (1 / 2) policy (policy h :: h) false = 0 := by
  unfold value MathlibExt.DiscountedSum.discountedValue
  simp [investment, row_false, no_payment]

private theorem post_move (b : Joint Acts) (h : History Acts) :
    value investment (1 / 2) policy (b :: h) false = if b false then 5 / 2 else 0 := by
  rw [value_rec investment (by norm_num) (by norm_num) _ _ _ (bounded false),
    value_after_prescription]
  cases hb : b false <;> norm_num [investment, policy, hb]

-- Both players originally play false at the root and true thereafter. Only player false
-- switches to the opposite plan, both at the root and after the resulting first move.
example :
    let σ : Policy Acts := fun h _ => !h.isEmpty
    let τ := deviate σ false (fun h => h.isEmpty)
    let h := historyAt τ [] 1
    τ [] false = true ∧ τ [] true = false ∧ τ h false = false ∧ τ h true = true :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Investing costs one today. It is profitable only because the opponent pays five tomorrow.
example : ¬ IsSubgamePerfect investment (1 / 2) policy := by
  intro hs
  have hx := hs.oneShot (by norm_num) (by norm_num) bounded [] false true
  dsimp only at hx
  rw [post_move, value_rec investment (by norm_num) (by norm_num) policy [] false
    (bounded false), value_after_prescription] at hx
  norm_num [investment, policy] at hx

end Investment

-- The two plays agree only on the first payoff. The bound uses this common prefix, not
-- equality of the complete streams.
private def delayed (h : History Actions) : Joint Actions := fun _ => !h.isEmpty

example : |value stage (1 / 2) delayed [] () - value stage (1 / 2) bad [] ()| ≤ 2 := by
  have ht := abs_value_sub_le_of_prefix stage (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num) delayed bad [] [] () (stage_bound ()) 1 (by
      intro n hn
      obtain rfl : n = 0 := by omega
      rfl)
  norm_num at ht ⊢
  exact ht

-- Same action now, different next action: both values at zero discount are minus one.
example : value stage 0 delayed [] () = value stage 0 bad [] () := by
  rw [value_rec stage le_rfl zero_lt_one _ _ _ (stage_bound ()), bad_value _ le_rfl zero_lt_one]
  norm_num [delayed, stage]

end MathlibExtTest.GameTheory.DiscountedRepeatedGame
