/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachinesMemNP
import Mathlib.Tactic.FinCases

/-!
# Tests of the three-processor open-shop verifier theorem

Two jobs have one unit task each, in different stages. The remaining tasks have duration zero.
Changing the first stage from requiring no processors to requiring processor `0` forces a conflict.

Source: the final test of a common verifier follows the test pattern in
`CSLibExtTest.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachinesMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open MultiprocessorTaskOpenShopThreeMachines
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance processingTime)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)

private def shop (M : List ℕ) : MultipurposeFlowShopThreeJobsInstance :=
  (3, [M, [0, 1]], [[1, 0], [0, 1]], 1)

private theorem simultaneous : multiprocessorTaskOpenShopThreeMachinesDec
    (bitEncode (shop [])) = true := by
  classical
  simp only [multiprocessorTaskOpenShopThreeMachinesDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨rfl, by unfold StagesWellFormed; decide, by decide⟩, fun _ _ => 0, ⟨?_, ?_⟩,
    by unfold completionTime processingTime; decide⟩
  · intro j s t h
    fin_cases j <;> fin_cases s <;> fin_cases t <;> simp_all [shop, processingTime]
  · intro j s k t h hμ
    fin_cases j <;> fin_cases s <;> fin_cases k <;> fin_cases t <;>
      simp_all [shop, processingTime]

private theorem conflict : multiprocessorTaskOpenShopThreeMachinesDec
    (bitEncode (shop [0])) = false := by
  classical
  simp only [multiprocessorTaskOpenShopThreeMachinesDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, σ, ⟨-, hm⟩, hb⟩
  have ends (j s) : σ j s + processingTime (shop [0]) j s ≤ 1 :=
    (Finset.le_sup (f := fun t => σ j t + processingTime (shop [0]) j t)
      (Finset.mem_univ s)).trans (hb j)
  have h₀ := ends ⟨0, by decide⟩ ⟨0, by decide⟩
  have h₁ := ends ⟨1, by decide⟩ ⟨1, by decide⟩
  have hd := hm ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
    (by decide) ⟨0, by decide, by decide⟩
  simp [processingTime, shop] at h₀ h₁ hd
  omega

-- The stage sets are compared as sets, even with no jobs to schedule.
example : multiprocessorTaskOpenShopThreeMachinesDec
    (bitEncode ((3, [[0, 1], [1, 0, 0]], [], 0) : MultipurposeFlowShopThreeJobsInstance)) =
      false := by
  have h : ¬ WellFormed (3, [[0, 1], [1, 0, 0]], [], 0) := by
    unfold WellFormed StagesWellFormed
    decide
  simp [multiprocessorTaskOpenShopThreeMachinesDec, h]

-- The single false bit decodes to 2, even though the encoder writes two bits for 2.
-- There are no jobs, and the sole stage has an empty processor set.
example : multiprocessorTaskOpenShopThreeMachinesDec
    (delimit (bitEncode (3 : ℕ)) ++ (delimit (bitEncode ([[]] : List (List ℕ))) ++
      (delimit [] ++ [false]))) = true := by
  have hd : bitDecode (α := MultipurposeFlowShopThreeJobsInstance)
      (delimit (bitEncode (3 : ℕ)) ++ (delimit (bitEncode ([[]] : List (List ℕ))) ++
        (delimit [] ++ [false]))) = some (3, [[]], [], 2) := rfl
  classical
  simp only [multiprocessorTaskOpenShopThreeMachinesDec, hd, decide_eq_true_eq]
  refine ⟨⟨rfl, by unfold StagesWellFormed; decide, by decide⟩, fun _ _ => 0,
    ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩, fun j => Fin.elim0 j⟩

-- The same polynomial-time verifier separates the two inputs on bounded certificates.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (shop [])).length ∧
      V (bitEncode (shop []), w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode (shop [0])).length ∧
      V (bitEncode (shop [0]), w) = true := by
  obtain ⟨p, V, hV, h⟩ := multiprocessorTaskOpenShopThreeMachines_mem_NP
  exact ⟨p, V, hV, (h _).mp simultaneous, fun hw => Bool.false_ne_true (conflict.symm.trans
    ((h _).mpr hw))⟩

end CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopThreeMachinesMemNP
