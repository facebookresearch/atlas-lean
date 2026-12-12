/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SimpleRandomWalkMaximum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for finite path counting

The examples specialize `ProbabilityTheory.SimpleRandomWalkMaximum.finite_path_counting` to all
four two-step paths, return to zero after two steps, and the unique zero-step path.
-/

namespace MathlibExtTest.Probability.SimpleRandomWalkMaximum

open MeasureTheory ProbabilityTheory ProbabilityTheory.SimpleRandomWalkMaximum

private def twoStepPaths : Fin 4 → Fin 3 → ℤ :=
  ![![0, 1, 2], ![0, 1, 0], ![0, -1, 0], ![0, -1, -2]]

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℤ) (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hSteps : ∀ i, ∀ᵐ ω ∂μ, X i ω = 1 ∨ X i ω = -1)
    (hFair : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2)
    (j : Fin 4) : μ {ω | positionPath X 2 ω = twoStepPaths j} = 1 / 4 := by
  have hp : twoStepPaths j ∈ admissiblePaths 2 := by
    fin_cases j <;> norm_num [twoStepPaths, admissiblePaths, Fin.forall_fin_two]
  convert finite_path_counting μ X hMeas hIndep hSteps hFair 2 {twoStepPaths j} using 1 <;>
    norm_num [Set.inter_singleton_of_mem hp]

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℤ) (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hSteps : ∀ i, ∀ᵐ ω ∂μ, X i ω = 1 ∨ X i ω = -1)
    (hFair : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2) :
    μ {ω | walkPosition X 2 ω = 0} = 1 / 2 := by
  have hset : admissiblePaths 2 ∩ {p | p 2 = 0} =
      {![0, 1, 0], ![0, -1, 0]} := by
    ext p
    constructor
    · rintro ⟨⟨h0, hstep⟩, h2⟩
      have h1 := hstep 0
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at h1
      rcases h1 with h1 | h1
      · left
        funext i
        fin_cases i <;> simp_all
      · right
        funext i
        fin_cases i <;> simp_all
    · rintro (rfl | rfl) <;> norm_num [admissiblePaths, Fin.forall_fin_two]
  have hne : (![0, 1, 0] : Fin 3 → ℤ) ≠ ![0, -1, 0] := by
    intro h
    have hi := congrFun h 1
    norm_num at hi
  convert finite_path_counting μ X hMeas hIndep hSteps hFair 2 {p | p 2 = 0} using 1 <;>
    norm_num [positionPath, hset, hne, Set.ncard_insert_of_notMem]
  convert (ENNReal.mul_div_mul_left (1 : ENNReal) (2 : ENNReal)
    (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)).symm using 1 <;>
    norm_num

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℤ) (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hSteps : ∀ i, ∀ᵐ ω ∂μ, X i ω = 1 ∨ X i ω = -1)
    (hFair : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2) :
    μ {ω | positionPath X 0 ω = fun _ => 0} = 1 := by
  have hp : (fun _ : Fin 1 => (0 : ℤ)) ∈ admissiblePaths 0 := by
    simp [admissiblePaths]
  convert finite_path_counting μ X hMeas hIndep hSteps hFair 0 {fun _ => 0} using 1 <;>
    simp [Set.inter_singleton_of_mem hp]

-- When the endpoint equals the barrier, the map can still change the path.
example : reflectAfterHit 1 (![0, 1, 0, 1] : Fin 4 → ℤ) = ![0, 1, 2, 1] := by decide

-- A path that does not hit the barrier is unchanged.
example : reflectAfterHit 2 (![0, 1, 0] : Fin 3 → ℤ) = ![0, 1, 0] := by decide

-- The bijection uses the *first* visit, even on a path with several visits to the level.
example : reflectAfterHit 1 (![0, 1, 0, 1, 0] : Fin 5 → ℤ) = ![0, 1, 2, 1, 2] := by decide

example : reflectAfterHit 1 (![0, 1, 2, 1, 2] : Fin 5 → ℤ) = ![0, 1, 0, 1, 0] := by
  let s : Fin 5 → ℤ := ![0, 1, 0, 1, 0]
  have hs : s ∈ admissiblePaths 4 ∩ {s | (∃ k, s k = 1) ∧ s (Fin.last 4) = 0} := by
    exact ⟨⟨by decide, by decide⟩, ⟨1, by decide⟩, by decide⟩
  have he : reflectAfterHit 1 s = ![0, 1, 2, 1, 2] := by decide
  rw [← he]
  exact (reflection_bijOn 4 (a := 1) (b := 0) (by decide) (by decide)).2.1 hs

section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (X : ℕ → Ω → ℤ) (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
  (hFair : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2)

-- Of sixteen four-step walks, four both reach level one and end at zero.
example : μ {ω | 1 ≤ partialSups (fun i ↦ walkPosition X i ω) 4 ∧ walkPosition X 4 ω = 0} =
    4 / 16 := by
  obtain ⟨he, hp⟩ := reflection_probability μ X hMeas hIndep hFair 4 (a := 1) (b := 0)
    (by decide) (by decide)
  exact he.trans (by norm_num [Nat.choose] at hp ⊢; exact hp)

-- The parity condition matters even when the reflected endpoint is in range.
example : μ {ω | 1 ≤ partialSups (fun i ↦ walkPosition X i ω) 4 ∧ walkPosition X 4 ω = -1} =
    0 := by
  obtain ⟨he, hp⟩ := reflection_probability μ X hMeas hIndep hFair 4 (a := 1) (b := -1)
    (by decide) (by decide)
  exact he.trans (by norm_num at hp ⊢; exact hp)

-- Matching parity does not help if the reflected endpoint exceeds the horizon.
example : μ {ω | 2 ≤ partialSups (fun i ↦ walkPosition X i ω) 3 ∧ walkPosition X 3 ω = -1} =
    0 := by
  obtain ⟨he, hp⟩ := reflection_probability μ X hMeas hIndep hFair 3 (a := 2) (b := -1)
    (by decide) (by decide)
  exact he.trans (by norm_num at hp ⊢; exact hp)

-- At horizon zero the unique path cannot visit any positive level.
example : μ {ω | 1 ≤ partialSups (fun i ↦ walkPosition X i ω) 0 ∧ walkPosition X 0 ω = 0} =
    0 := by
  obtain ⟨he, hp⟩ := reflection_probability μ X hMeas hIndep hFair 0 (a := 1) (b := 0)
    (by decide) (by decide)
  exact he.trans (by norm_num at hp ⊢; exact hp)

end

end MathlibExtTest.Probability.SimpleRandomWalkMaximum
