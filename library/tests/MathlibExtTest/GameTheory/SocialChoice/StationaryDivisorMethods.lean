/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SocialChoice.StationaryDivisorMethods
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for stationary divisor methods and breaking points

* Roundings: Webster's rounding (`δ = 1/2`) sends `3/4` to `{1}` and `1/2` to `{0, 1}`, and
  Jefferson's (`δ = 1`) sends `3/2` to `{1}`.
* Two states with populations `3` and `1` and two seats: the output of the `δ`-divisor method is
  `{(1, 1)}` for `δ ∈ (0, 1/2)` and `{(2, 0)}` for `δ ∈ (1/2, 1)`, Webster's method (`δ = 1/2`)
  outputs both, and the breaking points are `0`, `1/2` and `1`.
* Three states with population `1` and two seats: Adams's method (`δ = 0`) has no output.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.StationaryDivisorMethods

open MathlibExt.GameTheory.SocialChoice.StationaryDivisorMethods

/-! ## Roundings -/

-- Membership in the `δ`-rounding of a positive number, from the theorem.
theorem mem_rounding_iff {δ r : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hr : 0 < r) (t : ℕ) :
    t ∈ rounding δ r ↔ (t : ℝ) - 1 + δ ≤ r ∧ r ≤ t + δ :=
  (((divisorMethod_eq_apportionmentSet (⟨fun _ : Unit => 1, 1, fun _ => le_rfl, le_rfl⟩ :
    Instance Unit) h0 h1).2.2.2.1 r hr).1 t).1

-- Webster's rounding sends `3/4` to `{1}`.
example : rounding (1 / 2) (3 / 4) = {1} := by
  ext t
  rw [mem_rounding_iff (by norm_num) (by norm_num) (by norm_num), Set.mem_singleton_iff]
  rcases t with _ | _ | t
  · norm_num
  · norm_num
  · constructor
    · intro h
      push_cast at h
      linarith [h.1, (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    · intro h
      simp at h

-- Webster's rounding sends `1/2` to `{0, 1}`: a tie.
example : rounding (1 / 2) (1 / 2) = {0, 1} := by
  ext t
  rw [mem_rounding_iff (by norm_num) (by norm_num) (by norm_num), Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rcases t with _ | _ | t
  · norm_num
  · norm_num
  · constructor
    · intro h
      push_cast at h
      linarith [h.1, (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    · rintro (h | h) <;> simp at h

-- Jefferson's rounding sends `3/2` to `{1}`: it rounds down.
example : rounding 1 (3 / 2) = {1} := by
  ext t
  rw [mem_rounding_iff (by norm_num) (by norm_num) (by norm_num), Set.mem_singleton_iff]
  rcases t with _ | _ | t
  · norm_num
  · norm_num
  · constructor
    · intro h
      push_cast at h
      linarith [h.1, (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    · intro h
      simp at h

/-! ## Two states with populations `3` and `1`, and two seats -/

/-- Two states with populations `3` and `1`, and house size `2`. -/
def two : Instance (Fin 2) where
  p := ![3, 1]
  H := 2
  one_le_p i := by fin_cases i <;> simp
  one_le_H := by norm_num

-- Membership in the output for `two`, for `δ ∈ [0, 1]`.
theorem mem_two_iff {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (x : Fin 2 → ℕ) :
    x ∈ divisorMethod two δ ↔ x 0 + x 1 = 2 ∧ ∃ μ : ℝ, 0 < μ ∧
      ((x 0 : ℝ) - 1 + δ ≤ μ * 3 ∧ μ * 3 ≤ x 0 + δ) ∧ ((x 1 : ℝ) - 1 + δ ≤ μ ∧ μ ≤ x 1 + δ) := by
  simp only [divisorMethod, Set.mem_ofPred_eq, Fin.sum_univ_two, Fin.forall_fin_two]
  refine and_congr (by simp [two]) (exists_congr fun μ => and_congr_right fun hμ => ?_)
  have h3 : (0 : ℝ) < μ * 3 := by positivity
  rw [mem_rounding_iff h0 h1 (by simpa [two] using h3), mem_rounding_iff h0 h1 (by simpa [two])]
  simp [two]

-- The vectors with two seats in all.
theorem eq_of_sum {x : Fin 2 → ℕ} (h : x 0 + x 1 = 2) :
    x = ![0, 2] ∨ x = ![1, 1] ∨ x = ![2, 0] := by
  have hx : x = ![x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  have : x 0 ≤ 2 := by omega
  interval_cases h0 : x 0
  · exact Or.inl (hx.trans (by rw [show x 1 = 2 by omega]))
  · exact Or.inr (Or.inl (hx.trans (by rw [show x 1 = 1 by omega])))
  · exact Or.inr (Or.inr (hx.trans (by rw [show x 1 = 0 by omega])))

-- Below `1/2`, the output is `{(1, 1)}`.
theorem divisorMethod_two_low {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (1 / 2)) :
    divisorMethod two δ = {![1, 1]} := by
  obtain ⟨h0, h1⟩ := hδ
  ext x
  rw [mem_two_iff h0.le (by linarith), Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, μ, hμ, ⟨a1, a2⟩, ⟨b1, b2⟩⟩
    rcases eq_of_sum hs with rfl | rfl | rfl
    · simp at a2 b1
      linarith
    · rfl
    · simp at a1 b2
      linarith
  · rintro rfl
    refine ⟨rfl, δ, h0, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith

-- Above `1/2`, the output is `{(2, 0)}`.
theorem divisorMethod_two_high {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2) 1) :
    divisorMethod two δ = {![2, 0]} := by
  obtain ⟨h0, h1⟩ := hδ
  ext x
  rw [mem_two_iff (by linarith) h1.le, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, μ, hμ, ⟨a1, a2⟩, ⟨b1, b2⟩⟩
    rcases eq_of_sum hs with rfl | rfl | rfl
    · simp at a2 b1
      linarith
    · simp at a2 b1
      linarith
    · rfl
  · rintro rfl
    refine ⟨rfl, δ, by linarith, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith

-- Webster's method outputs both vectors: `1/2` is a tie.
example : ![1, 1] ∈ divisorMethod two (1 / 2) ∧ ![2, 0] ∈ divisorMethod two (1 / 2) := by
  constructor <;> rw [mem_two_iff (by norm_num) (by norm_num)] <;>
    exact ⟨rfl, 1 / 2, by norm_num, by norm_num, by norm_num⟩

/-- The breaking points of `two`, as a sequence: `0`, `1/2`, `1`. -/
noncomputable def σ₂ (i : ℕ) : ℝ := if i = 0 then 0 else if i = 1 then 1 / 2 else 1

theorem isBreakingSeq_two : IsBreakingSeq two 2 σ₂ := by
  refine ⟨by simp [σ₂], by simp [σ₂], fun i hi => ?_⟩
  have s0 : σ₂ 0 = 0 := by simp [σ₂]
  have s1 : σ₂ (0 + 1) = 1 / 2 := by simp [σ₂]
  have s2 : σ₂ (1 + 1) = 1 := by simp [σ₂]
  interval_cases i
  · rw [s0, s1]
    refine ⟨by norm_num, ⟨⟨⟨by norm_num, by norm_num⟩, fun δ₁ h₁ δ₂ h₂ => ?_⟩, fun δ hδ => ?_⟩⟩
    · rw [divisorMethod_two_low h₁, divisorMethod_two_low h₂]
    · obtain ⟨⟨hδ0, hδ1⟩, hc⟩ := hδ
      by_contra hlt
      push Not at hlt
      have e := hc (1 / 4) ⟨by norm_num, by linarith⟩ ((1 / 2 + δ) / 2) ⟨by linarith, by linarith⟩
      rw [divisorMethod_two_low ⟨by norm_num, by norm_num⟩,
        divisorMethod_two_high ⟨by linarith, by linarith⟩, Set.singleton_eq_singleton_iff] at e
      have := congrFun e 0
      simp at this
  · rw [show σ₂ 1 = 1 / 2 from s1, s2]
    refine ⟨by norm_num, ⟨⟨⟨by norm_num, le_rfl⟩, fun δ₁ h₁ δ₂ h₂ => ?_⟩, fun δ hδ => hδ.1.2⟩⟩
    rw [divisorMethod_two_high h₁, divisorMethod_two_high h₂]

-- The breaking points of `two` are `0`, `1/2` and `1`.
example : breakingPoints two = {0, 1 / 2, 1} := by
  ext τ
  simp only [breakingPoints, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, σ, h, i, hi, rfl⟩
    obtain ⟨rfl, he⟩ := isBreakingSeq_two.unique h
    rw [← he i hi]
    interval_cases i <;> simp [σ₂]
  · rintro (rfl | rfl | rfl)
    · exact ⟨2, σ₂, isBreakingSeq_two, 0, by norm_num, by simp [σ₂]⟩
    · exact ⟨2, σ₂, isBreakingSeq_two, 1, by norm_num, by simp [σ₂]⟩
    · exact ⟨2, σ₂, isBreakingSeq_two, 2, le_rfl, by simp [σ₂]⟩

/-! ## Adams's method with fewer seats than states -/

/-- Three states with population `1`, and house size `2`. -/
def three : Instance (Fin 3) where
  p := fun _ => 1
  H := 2
  one_le_p _ := le_rfl
  one_le_H := by norm_num

-- Adams's method gives every state a seat, so with two seats for three states it has no output.
example : divisorMethod three 0 = ∅ :=
  (divisorMethod_eq_apportionmentSet three le_rfl zero_le_one).2.2.2.2.2 rfl (by simp [three])

end MathlibExtTest.GameTheory.SocialChoice.StationaryDivisorMethods
