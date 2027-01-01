/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Cheminformatics.JointReferenceSimilarity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tests for joint similarity

The real-valued formula on a nonempty finite reference set `M` returns even a nonphysical
singleton score, and translates with a uniform shift. For physical scores `s r ∈ [0, 1]`
on `M`, `{0, 1}` with scores `(1, 0)` gives `-1/2`. On the references `{0, 1, 2}`, candidate
`false` has profile `(1, 0, 0)` and attains the sharp lower bound `-2/3`. Candidate `true`
has profile `(1/2, 1/2, 1/2)` and scores `1/2`, so `true` is the unique median molecule in
`{false, true}`. The geometric mean of a nonnegative profile is nonnegative; a zero makes it
zero, while positive scores make it positive. Without a finite candidate set even physical
singleton scores need not attain a maximum.
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.JointReferenceSimilarity

example : jointSimilarity {7} (Finset.singleton_nonempty (7 : ℕ)) (fun r => (r : ℝ) / 2) =
    7 / 2 := by simp

private abbrev refs : Finset ℕ := {0, 1, 2}

private theorem refs_nonempty : refs.Nonempty := ⟨0, by decide⟩

private def polarized (r : ℕ) : ℝ := if r = 0 then 1 else 0

private noncomputable def balanced (_ : ℕ) : ℝ := 1 / 2

private theorem balanced_score : jointSimilarity refs refs_nonempty balanced = 1 / 2 :=
  jointSimilarity_of_constant refs_nonempty balanced (fun _ _ => rfl)

-- Compute directly from the formula, independently of the general sharpness theorem.
private theorem polarized_score : jointSimilarity refs refs_nonempty polarized = -(2 / 3) := by
  norm_num [jointSimilarity, refs, polarized, Finset.sum_insert, Finset.sup'_insert,
    Finset.inf'_insert, max_def, min_def]

example : jointSimilarity ({0, 1} : Finset ℕ) (by decide) polarized = -(1 / 2) := by
  norm_num [jointSimilarity, polarized, Finset.sum_insert, Finset.sup'_insert,
    Finset.inf'_insert, max_def, min_def]

example (s : ℕ → ℝ) (hs : ∀ r ∈ refs, s r ∈ Set.Icc 0 1) :
    jointSimilarity refs refs_nonempty polarized = -(2 / 3) ∧
      -(2 / 3) ≤ jointSimilarity refs refs_nonempty s := by
  refine ⟨polarized_score, ?_⟩
  have h := sharpLowerBound_le_jointSimilarity refs_nonempty s hs
  norm_num [refs] at h ⊢
  exact h

-- A second nonzero entry changes the joint score from -2/3 to -1/3 even though both
-- profiles still have a zero entry (and hence geometric mean zero).
example : jointSimilarity refs refs_nonempty (fun r => if r = 2 then 0 else 1) = -(1 / 3) ∧
    jointSimilarity refs refs_nonempty polarized <
      jointSimilarity refs refs_nonempty (fun r => if r = 2 then 0 else 1) := by
  rw [polarized_score]
  norm_num [jointSimilarity, refs, Finset.sum_insert, Finset.sup'_insert, Finset.inf'_insert,
    max_def, min_def]

private theorem polarized_lt_balanced :
    jointSimilarity refs refs_nonempty polarized < jointSimilarity refs refs_nonempty balanced := by
  rw [polarized_score, balanced_score]
  norm_num

example : jointSimilarity refs refs_nonempty (fun r => polarized r + 2) = 4 / 3 := by
  rw [jointSimilarity_add_const, polarized_score]
  norm_num

private noncomputable def sim (r : ℕ) (m : Bool) : ℝ := if m then balanced r else polarized r

example (m : Bool) : IsMedianMolecule refs refs_nonempty sim {false, true} m ↔ m = true := by
  constructor
  · intro hm
    cases m with
    | false => exact False.elim (polarized_lt_balanced.not_ge (hm.2 true (by simp)))
    | true => rfl
  · rintro rfl
    refine ⟨by simp, fun m _ => ?_⟩
    cases m
    · exact polarized_lt_balanced.le
    · exact le_rfl

-- `jointSimilarity_spec` for the two candidates: the mean is at most one, and a median exists.
example : (∑ r ∈ refs, sim r false) / (refs.card : ℝ) ≤ 1 ∧
    ∃ m, IsMedianMolecule refs refs_nonempty sim {false, true} m := by
  have h := jointSimilarity_spec ℕ Bool refs refs_nonempty sim {false, true} (by simp)
    (fun r _ m _ => by cases m <;> by_cases h : r = 0 <;> norm_num [sim, balanced, polarized, h])
  exact ⟨(h.1 false (by simp)).2.2.2.1, h.2.2⟩

-- The geometric mean ranks a zero-containing profile below a strictly positive one,
-- but unlike the joint score it cannot distinguish different zero-containing profiles.
example {α : Type*} (M : Finset α) (hM : M.Nonempty) (s t : α → ℝ) {i : α} (hi : i ∈ M)
    (hz : s i = 0) (ht : ∀ r ∈ M, 0 < t r) :
    (∏ r ∈ M, s r) ^ (1 / (M.card : ℝ)) = 0 ∧ 0 < (∏ r ∈ M, t r) ^ (1 / (M.card : ℝ)) := by
  rw [Finset.prod_eq_zero hi hz, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr
    hM.card_pos.ne'))]
  exact ⟨rfl, Real.rpow_pos_of_pos (Finset.prod_pos ht) _⟩

example {α : Type*} (M : Finset α) (s : α → ℝ) (hs : ∀ r ∈ M, 0 ≤ s r) :
    0 ≤ (∏ r ∈ M, s r) ^ (1 / (M.card : ℝ)) :=
  Real.rpow_nonneg (Finset.prod_nonneg hs) _

-- In the open unit interval, the midpoint with 1 is always a better singleton candidate.
example : ¬ ∃ m : Set.Ioo (0 : ℝ) 1, ∀ m' : Set.Ioo (0 : ℝ) 1,
    jointSimilarity {0} (Finset.singleton_nonempty (0 : ℕ)) (fun _ => (m' : ℝ)) ≤
      jointSimilarity {0} (Finset.singleton_nonempty (0 : ℕ)) (fun _ => (m : ℝ)) := by
  rintro ⟨m, hm⟩
  have hp := m.property
  let m' : Set.Ioo (0 : ℝ) 1 := ⟨(m + 1) / 2, by constructor <;> linarith [hp.1, hp.2]⟩
  have h := hm m'
  simp only [jointSimilarity_singleton] at h
  change ((m : ℝ) + 1) / 2 ≤ m at h
  linarith [hp.2]

end Domains.Chemistry.Cheminformatics.JointReferenceSimilarity
