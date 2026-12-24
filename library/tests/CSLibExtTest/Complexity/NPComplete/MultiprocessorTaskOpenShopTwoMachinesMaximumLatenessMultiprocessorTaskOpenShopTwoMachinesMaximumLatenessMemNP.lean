/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessMultiprocessorTaskOpenShopTwoMachinesMaximumLatenessMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLateness

open MetaMathlibExt.BitstringEncoding
open MultipurposeOpenShopTwoMachinesMaximumLateness
  (MultipurposeOpenShopTwoMachinesMaximumLatenessInstance)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed)

/-- One verifier works on all encoded instances and rejects every undecodable input. -/
example :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), Cslib.Complexity.IsPolyTime R ∧
      (∀ i : MultipurposeOpenShopTwoMachinesMaximumLatenessInstance,
        (∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w)) ↔
          WellFormed i ∧ MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessFeasible i) ∧
      ∀ x, bitDecode (α := MultipurposeOpenShopTwoMachinesMaximumLatenessInstance) x = none →
        ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hp, h⟩ := multiprocessorTaskOpenShopTwoMachinesMaximumLateness_mem_NP
  refine ⟨p, R, hp, fun i => ?_, fun x hx w hw => ?_⟩
  · rw [← h]
    simp [multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec]
  · cases hr : R (x, w)
    · rfl
    · have ht := (h x).mpr ⟨w, hw, hr⟩
      simp [multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec, hx] at ht

/-- Two jobs with unit tasks on the stages `{M_1}` and `{M_2}`, due dates `1` and `3`, and
bound `y = 2 - 1 = 1`. -/
abbrev yesInstance : MultipurposeOpenShopTwoMachinesMaximumLatenessInstance :=
  ([[0], [1]], [[1, 1], [1, 1]], [1, 3], (2, 1))

/-- The instance is a yes-instance: job `j` runs stage `j` first, so both jobs finish at
time `2`, and the lateness of each job is at most `1`. -/
theorem yesInstance_accepted :
    WellFormed yesInstance ∧ MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessFeasible
      yesInstance := by
  have h₀ : ∀ j s : Fin 2,
      MultipurposeOpenShopTwoMachinesMaximumLateness.processingTime yesInstance j s = 1 := by
    decide
  have hp (j : MultipurposeOpenShopTwoMachinesMaximumLateness.Job yesInstance)
      (s : MultipurposeOpenShopTwoMachinesMaximumLateness.Stage yesInstance) :
      MultipurposeOpenShopTwoMachinesMaximumLateness.processingTime yesInstance j s = 1 :=
    h₀ j s
  have unit (a c : ℕ) (h : a ≠ c) : Disjoint (Finset.Ico a (a + 1)) (Finset.Ico c (c + 1)) := by
    rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton]
    exact Finset.disjoint_singleton.mpr h
  have h₁ : ∀ j s s' : Fin 2, s ≠ s' →
      (if j.val = s.val then 0 else 1 : ℕ) ≠ (if j.val = s'.val then 0 else 1) := by decide
  have h₂ : ∀ j s l s' : Fin 2, (j, s) ≠ (l, s') →
      (∃ k ∈ [[0], [1]].get s, k ∈ [[0], [1]].get s') →
        (if j.val = s.val then 0 else 1 : ℕ) ≠ (if l.val = s'.val then 0 else 1) := by decide
  refine ⟨?_, fun j s => if j.val = s.val then 0 else 1, ⟨fun j s s' hs => ?_,
    fun j s l s' hne hk => ?_⟩, ?_⟩
  · unfold WellFormed StagesWellFormed
    decide
  · rw [hp, hp]
    exact unit _ _ (h₁ j s s' hs)
  · rw [hp, hp]
    exact unit _ _ (h₂ j s l s' hne hk)
  · decide

/-- The encoded yes-instance has a short accepted certificate. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode yesInstance).length ∧
        R (bitEncode yesInstance, w) = true := by
  obtain ⟨p, R, hp, h⟩ := multiprocessorTaskOpenShopTwoMachinesMaximumLateness_mem_NP
  refine ⟨p, R, hp, (h _).mp ?_⟩
  simp only [multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  exact yesInstance_accepted

/-- The same jobs with only one due date form a malformed instance, which is rejected. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode
        (([[0], [1]], [[1, 1], [1, 1]], [3], (2, 1)) :
          MultipurposeOpenShopTwoMachinesMaximumLatenessInstance)).length →
        R (bitEncode (([[0], [1]], [[1, 1], [1, 1]], [3], (2, 1)) :
          MultipurposeOpenShopTwoMachinesMaximumLatenessInstance), w) = false := by
  obtain ⟨p, R, hp, h⟩ := multiprocessorTaskOpenShopTwoMachinesMaximumLateness_mem_NP
  refine ⟨p, R, hp, fun w hw => ?_⟩
  cases hr : R (bitEncode (([[0], [1]], [[1, 1], [1, 1]], [3], (2, 1)) :
    MultipurposeOpenShopTwoMachinesMaximumLatenessInstance), w)
  · rfl
  · have ht := (h _).mpr ⟨w, hw, hr⟩
    simp [multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec, WellFormed] at ht

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLateness
