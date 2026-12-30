/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AffineMaximizer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.AffineMaximizer

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.AffineMaximizer

private def subrange : Set (Fin 3) := {a | a = 0 ∨ a = 1}

private def first : subrange := ⟨0, Or.inl rfl⟩

private def second : subrange := ⟨1, Or.inr rfl⟩

private def weights (i : Fin 2) : ℝ := if i = 0 then 2 else 3

private def offset (a : subrange) : ℝ := if (a : Fin 3) = 0 then 0 else 1

private def valuations (i : Fin 2) (a : Fin 3) : ℝ :=
  if a = 2 then 100 else if a = 1 then 1 else if i = 0 then 2 else 0

private noncomputable def rule (v : Fin 2 → Fin 3 → ℝ) : subrange :=
  if affineScore weights offset v first ≤ affineScore weights offset v second then second
  else first

private theorem maximizes : MaximizesScore rule weights offset := by
  intro v a
  rcases a.property with ha | ha
  · have he : a = first := Subtype.ext ha
    subst a
    unfold rule
    split
    · assumption
    · exact le_rfl
  · have he : a = second := Subtype.ext ha
    subst a
    unfold rule
    split
    · exact le_rfl
    · exact le_of_lt (lt_of_not_ge (by assumption))

-- Outcome 2 has even higher welfare but is not in the permitted subrange.
example : VCG.welfare (weightedProfile weights valuations) (2 : Fin 3) = 500 := by
  norm_num [VCG.welfare, weightedProfile, weights, valuations, Fin.sum_univ_two]

private theorem scores : affineScore weights offset valuations first = 4 ∧
    affineScore weights offset valuations second = 6 := by
  norm_num [affineScore, offset, first, second, VCG.welfare, weightedProfile, weights,
    valuations, Fin.sum_univ_two]

private theorem chosen : rule valuations = second := by
  have hs : affineScore weights offset valuations first ≤
      affineScore weights offset valuations second := by rw [scores.1, scores.2]; norm_num
  simp only [rule, ite_eq_left hs]

-- The score offset and the paying agent's weight both affect the payment.
example : weightedGrovesPayment weights offset (fun _ _ ↦ 5) rule valuations 0 = 3 := by
  have hothers := VCG.welfare_eq (weightedProfile weights valuations) (0 : Fin 2) (1 : Fin 3)
  have hother : VCG.othersWelfare (weightedProfile weights valuations) (0 : Fin 2) 1 = 3 := by
    norm_num [VCG.welfare, weightedProfile, weights, valuations, Fin.sum_univ_two] at hothers
    linarith
  simp only [weightedGrovesPayment, chosen]
  change (5 : ℝ) - (offset second + VCG.othersWelfare (weightedProfile weights valuations) 0 1) /
    weights 0 = 3
  norm_num [offset, second, weights, hother]

example : IsAffineMaximizer rule := by
  refine ⟨weights, offset, ?_, ⟨0, by norm_num [weights]⟩, maximizes⟩
  intro i
  unfold weights
  split <;> norm_num

example : IsWeightedGrovesMechanism rule
    (weightedGrovesPayment weights offset (fun _ _ ↦ 5) rule) := by
  refine ⟨weights, offset, fun _ _ ↦ 5, ?_, ⟨0, by norm_num [weights]⟩, maximizes,
    fun _ _ _ ↦ rfl, rfl⟩
  intro i
  unfold weights
  split <;> norm_num

-- Positive weights must witness the affine choice even when there are no payments to check.
example : ¬ IsWeightedGrovesMechanism (ι := Empty) (fun _ ↦ first) (fun _ _ ↦ 0) := by
  rintro ⟨_, _, _, _, ⟨i, _⟩, _⟩
  exact i.elim

-- With one outcome and one agent, charging the reported value would require a pivot
-- that changes with the agent's own report.
example : ¬ IsWeightedGrovesMechanism (ι := Unit) (S := (Set.univ : Set Unit))
    (fun _ ↦ ⟨(), trivial⟩) (fun v i ↦ v i ()) := by
  rintro ⟨w, c, h, -, -, -, hh, hp⟩
  let v : Unit → Unit → ℝ := fun _ _ ↦ 0
  have h₀ := congrFun (congrFun hp v) ()
  have h₁ := congrFun (congrFun hp (Function.update v () (fun _ ↦ 1))) ()
  simp only [weightedGrovesPayment, hh () v, VCG.othersWelfare, Finset.univ_unique,
    Finset.erase_singleton, Finset.sum_empty, Function.update_self] at h₀ h₁
  exact zero_ne_one (h₀.trans h₁.symm)

example : weights 0 * (valuations 0 (rule valuations : Fin 3) -
    weightedGrovesPayment weights offset (fun _ _ ↦ 5) rule valuations 0) = -4 := by
  rw [weight_mul_utility_eq_score_sub_pivot _ _ _ _ _ _ (by norm_num [weights]), chosen, scores.2]
  norm_num [weights]

-- Requiring at least one positive weight excludes a zero-agent witness.
example : ¬ IsAffineMaximizer (ι := Empty) (fun _ ↦ first) := by
  rintro ⟨_, _, _, ⟨i, _⟩, _⟩
  exact i.elim

-- With one agent and two outcomes, always choosing the lower-valued outcome cannot maximize
-- any affine score with a positive weight and fixed offsets.
private noncomputable def lowerValuedOutcome (v : Unit → Bool → ℝ) : (Set.univ : Set Bool) :=
  if v () true ≤ v () false then ⟨true, trivial⟩ else ⟨false, trivial⟩

example : ¬ IsAffineMaximizer lowerValuedOutcome := by
  rintro ⟨w, c, -, ⟨i, hi⟩, hmax⟩
  have hf := hmax (fun _ b ↦ if b then 0 else 1) ⟨false, trivial⟩
  have ht := hmax (fun _ b ↦ if b then 1 else 0) ⟨true, trivial⟩
  norm_num [lowerValuedOutcome, affineScore, VCG.welfare, weightedProfile] at hf ht
  cases i
  linarith

-- A nonconstant rule that ignores the second agent is witnessed by weights (1, 0).
private noncomputable def firstAgentChoice (v : Fin 2 → Bool → ℝ) : (Set.univ : Set Bool) :=
  if v 0 false ≤ v 0 true then ⟨true, trivial⟩ else ⟨false, trivial⟩

example : IsAffineMaximizer firstAgentChoice := by
  refine ⟨fun i ↦ if i = 0 then 1 else 0, fun _ ↦ 0, ?_, ⟨0, by norm_num⟩, ?_⟩
  · intro i
    change (0 : ℝ) ≤ (if i = 0 then 1 else 0)
    split <;> norm_num
  · intro v a
    obtain ⟨b, -⟩ := a
    have h : v 0 b ≤ v 0 (firstAgentChoice v : Bool) := by
      unfold firstAgentChoice
      split_ifs <;> cases b <;> simp <;> linarith
    simpa [affineScore, VCG.welfare, weightedProfile, Fin.sum_univ_two] using h

-- The ignored agent could overturn the tie at the first agent's zero report if its
-- weight were positive, no matter which payments and offsets were chosen.
example (p : (Fin 2 → Bool → ℝ) → Fin 2 → ℝ) : ¬ IsWeightedGrovesMechanism firstAgentChoice p := by
  rintro ⟨w, c, _, hw, -, hmax, -⟩
  let x := (c ⟨true, trivial⟩ - c ⟨false, trivial⟩ + 1) / w 1
  have hm := hmax (fun i a ↦ if i = 1 ∧ a = false then x else 0) ⟨false, trivial⟩
  norm_num [firstAgentChoice, affineScore, VCG.welfare, weightedProfile, Fin.sum_univ_two,
    x, mul_div_cancel₀ _ (hw 1).ne'] at hm
  linarith

-- Maximizing a difference of valuations allows the second agent to count negatively, unlike
-- an affine maximizer. The two profiles reverse which outcome both agents strictly prefer.
private noncomputable def valueDifferenceChoice (v : Fin 2 → Bool → ℝ) : (Set.univ : Set Bool) :=
  if v 0 false - v 1 false ≤ v 0 true - v 1 true then ⟨true, trivial⟩ else ⟨false, trivial⟩

example : ¬ IsAffineMaximizer valueDifferenceChoice := by
  rintro ⟨w, c, hw, ⟨i, hi⟩, hmax⟩
  have ht := hmax (fun j b ↦ if b then (if j = 0 then 1 else 2) else 0) ⟨true, trivial⟩
  have hf := hmax (fun j b ↦ if b then 0 else (if j = 0 then 1 else 2)) ⟨false, trivial⟩
  norm_num [valueDifferenceChoice, affineScore, VCG.welfare, weightedProfile,
    Fin.sum_univ_two] at ht hf
  have h₀ := hw 0
  have h₁ := hw 1
  rcases (Fin.exists_fin_two (p := fun j ↦ 0 < w j)).mp ⟨i, hi⟩ with h | h <;> linarith

end MathlibExtTest.GameTheory.MechanismDesign.AffineMaximizer
