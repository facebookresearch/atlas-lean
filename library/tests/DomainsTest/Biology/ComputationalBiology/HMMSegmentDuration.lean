/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HMMSegmentDuration
import Mathlib.Tactic.NormNum

/-!
# Tests for segment duration laws in hidden Markov models

A two-state model whose state `true` has self-transition weight `3/4` (its sojourn weights from
the path-sum definition, the first-step decomposition, and the geometric law), a ladder of three
states with skip weights `(1/2, 1/4, 1/4)`, a chain of two self-looping states with `p = 1/2`, a
non-stochastic ladder, the explicit counter with a fixed duration, a window law and a geometric
law, and the comparison theorem at these parameters.
-/

@[expose] public section

open Finset ProbabilityTheory Cslib.MachineLearning.Sequence.HiddenMarkov
open Domains.Biology.ComputationalBiology.HMMSegmentDuration

namespace DomainsTest.Biology.ComputationalBiology.HMMSegmentDuration

/-- A two-state model: from `true` stay with weight `3/4` and leave with `1/4`; from `false` move
to either state with weight `1/2`. -/
noncomputable def twoState : HMM Bool Unit ℝ where
  init _ := 1 / 2
  trans
    | true, true => 3 / 4
    | true, false => 1 / 4
    | false, _ => 1 / 2
  emit _ _ := 1

/-- The two-state model is stochastic. -/
example : IsStochastic twoState := by
  unfold IsStochastic
  refine ⟨?_, ?_⟩
  · rintro (_ | _) (_ | _) <;> norm_num [twoState]
  · rintro (_ | _) <;> norm_num [twoState, Fintype.sum_bool]

/-- The path-sum definition at length zero: a path starting outside `{true}` leaves at once. -/
example : sojournProb twoState {true} false 0 = 1 := by
  unfold sojournProb
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  simp

/-- A path starting in `{true}` cannot leave at length zero. -/
example : sojournProb twoState {true} true 0 = 0 := by
  rw [sojournProb_zero]
  simp

/-- One position in `true`, by the first-step decomposition: `(3/4) · 0 + (1/4) · 1`. -/
example : sojournProb twoState {true} true 1 = 1 / 4 := by
  rw [sojournProb_succ]
  norm_num [sojournProb_zero, Fintype.sum_bool, twoState]

/-- Two positions in `true`, by the first-step decomposition: `(3/4)(1/4)`. -/
example : sojournProb twoState {true} true 2 = 3 / 16 := by
  rw [sojournProb_succ, Fintype.sum_bool, sojournProb_succ, sojournProb_succ]
  norm_num [sojournProb_zero, Fintype.sum_bool, twoState]

/-- Three positions in `true` by the geometric law with `p = 1/4`: `(1/4)(3/4)^2 = 9/64`. -/
example : sojournProb twoState {true} true 3 = 9 / 64 := by
  rw [sojournProb_singleton twoState (p := 1 / 4) (by norm_num [twoState, Fintype.sum_bool])
    (by norm_num [twoState])]
  norm_num [geometricTrialsPMF]

/-- The whole state set is never left. -/
example : sojournProb twoState univ true 2 = 0 := by
  simp [sojournProb_succ, sojournProb_zero]

/-- The entry weights into `{true}` from `false`: one position has weight `(1/2)(1/4)`. -/
example : entryDurationProb twoState {true} false 1 = 1 / 8 := by
  unfold entryDurationProb
  rw [sum_singleton, sojournProb_succ]
  norm_num [sojournProb_zero, Fintype.sum_bool, twoState]

/-- Skip weights `(1/2, 1/4, 1/4)` on durations `1, 2, 3`. -/
noncomputable def wLadder : ℕ → ℝ := fun d =>
  if d = 1 then 1 / 2 else if d = 2 ∨ d = 3 then 1 / 4 else 0

theorem wLadder_nonneg : ∀ d, 0 ≤ wLadder d := by
  intro d
  unfold wLadder
  split_ifs <;> norm_num

theorem wLadder_supp : ∀ d, ¬(1 ≤ d ∧ d ≤ 3) → wLadder d = 0 := by
  intro d hd
  unfold wLadder
  split_ifs with h1 h2
  · exact absurd ⟨by omega, by omega⟩ hd
  · exact absurd ⟨by omega, by omega⟩ hd
  · rfl

theorem wLadder_sum : ∑ k : Fin 3, wLadder (k + 1) = 1 := by
  simp [Fin.sum_univ_three, wLadder]
  norm_num

/-- The ladder's transition weights: entry skips to the state with one further state, and
deterministic steps down the ladder. -/
example : (ladder 3 wLadder).trans none (some 1) = 1 / 4 ∧
    (ladder 3 wLadder).trans (some 2) (some 1) = 1 ∧
    (ladder 3 wLadder).trans (some 0) none = 1 ∧
    (ladder 3 wLadder).trans (some 2) (some 0) = 0 ∧
    (ladder 3 wLadder).trans none none = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [ladder, wLadder, Fin.sum_univ_three]
  norm_num

/-- The ladder with these weights is stochastic. -/
example : IsStochastic (ladder 3 wLadder) :=
  ladder_isStochastic wLadder_nonneg wLadder_sum.le

/-- Weights summing to more than `1` give a negative entry self-transition. -/
example : ¬IsStochastic (ladder 1 fun _ => 2) := by
  intro h
  have h1 := h.1 none none
  simp [ladder] at h1

/-- The ladder's duration law: `1/2` at `1`, `1/4` at `2`, and `0` beyond `D = 3` and at `0`. -/
example : entryDurationProb (ladder 3 wLadder) (univ.erase none) none 1 = 1 / 2 ∧
    entryDurationProb (ladder 3 wLadder) (univ.erase none) none 2 = 1 / 4 ∧
    entryDurationProb (ladder 3 wLadder) (univ.erase none) none 4 = 0 ∧
    entryDurationProb (ladder 3 wLadder) (univ.erase none) none 0 = 0 := by
  simp only [entryDurationProb_ladder]
  norm_num [wLadder]

/-- A ladder state with two further states is held exactly three positions, by the first-step
decomposition: the weight of exactly three positions is `1`. -/
example : sojournProb (ladder 3 wLadder) (univ.erase none) (some 2) 3 = 1 := by
  simp [sojournProb_succ, sojournProb_zero, Fintype.sum_option, ladder, Fin.sum_univ_three]

/-- The chain of two self-looping states with `p = 1/2`: its transition weights. -/
example : (selfLoopChain 2 (1 / 2)).trans (some 1) (some 1) = 1 / 2 ∧
    (selfLoopChain 2 (1 / 2)).trans (some 1) (some 0) = 1 / 2 ∧
    (selfLoopChain 2 (1 / 2)).trans (some 0) none = 1 / 2 ∧
    (selfLoopChain 2 (1 / 2)).trans none (some 1) = 1 ∧
    (selfLoopChain 2 (1 / 2)).trans (some 0) (some 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [selfLoopChain]
  norm_num

/-- The chain is stochastic. -/
example : IsStochastic (selfLoopChain 2 (1 / 2)) :=
  selfLoopChain_isStochastic (by norm_num) (by norm_num)

/-- The chain's duration law `NB(2, 1/2)`: `0` at `1`, `1/4` at `2` and at `3`. -/
example : entryDurationProb (selfLoopChain 2 (1 / 2)) (univ.erase none) none 1 = 0 ∧
    entryDurationProb (selfLoopChain 2 (1 / 2)) (univ.erase none) none 2 = 1 / 4 ∧
    entryDurationProb (selfLoopChain 2 (1 / 2)) (univ.erase none) none 3 = 1 / 4 := by
  simp only [entryDurationProb_selfLoopChain (by norm_num : 1 ≤ 2)]
  norm_num [negBinomialTrialsPMF, Nat.choose]

/-- The last chain state is geometric, by the first-step decomposition: two positions have weight
`(1/2)(1/2)`. -/
example : sojournProb (selfLoopChain 1 (1 / 2)) (univ.erase none) (some 0) 2 = 1 / 4 := by
  simp [sojournProb_succ, sojournProb_zero, Fintype.sum_option, selfLoopChain]
  norm_num

/-- The chain's durations are not the ladder's bounded law. -/
example : entryDurationProb (selfLoopChain 2 (1 / 2)) (univ.erase none) none ≠ wLadder :=
  entryDurationProb_selfLoopChain_ne (D := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun d hd => wLadder_supp d (by omega))

/-- A fixed duration of `20` positions. -/
example : explicitDurationProb (fun c => if c = 20 then 1 else 0) 20 = 1 ∧
    explicitDurationProb (fun c => if c = 20 then 1 else 0) 19 = 0 := by
  simp [explicitDurationProb_eq]

/-- A counter sampled as `3` is held three positions, not two. -/
example : explicitDurationProb (fun c => if c = 3 then 1 else 0) 2 = 0 := by
  simp [explicitDurationProb_eq]

/-- A uniform window law on `{15, …, 30}`: each duration has weight `1/16`. -/
example : explicitDurationProb (fun c => if 15 ≤ c ∧ c ≤ 30 then 1 / 16 else 0) 17 = 1 / 16 := by
  simp [explicitDurationProb_eq]

/-- A geometric counter law with `p = 1/4`. -/
example : explicitDurationProb (geometricTrialsPMF (1 / 4)) 3 = 9 / 64 := by
  rw [explicitDurationProb_eq]
  norm_num [geometricTrialsPMF]

/-- The comparison theorem at `D = 3`, the skip weights `(1/2, 1/4, 1/4)`, `r = 2` and
`p = 1/2`: its hypotheses hold, and the explicit counter and the ladder agree at `d = 3`. -/
example : explicitDurationProb wLadder 3 =
    entryDurationProb (ladder 3 wLadder) (univ.erase none) none 3 := by
  obtain ⟨⟨-, hL⟩, hE, -⟩ := segmentDuration_constructions wLadder_nonneg wLadder_supp
    wLadder_sum (r := 2) (by norm_num) (p := 1 / 2) (by norm_num) (by norm_num)
  rw [hL, hE]

end DomainsTest.Biology.ComputationalBiology.HMMSegmentDuration
