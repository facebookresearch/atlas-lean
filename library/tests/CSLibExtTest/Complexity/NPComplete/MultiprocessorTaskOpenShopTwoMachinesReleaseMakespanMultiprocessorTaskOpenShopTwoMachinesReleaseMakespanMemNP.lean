/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanMultiprocessorTaskOpenShopTwoMachinesReleaseMakespanMemNP

/-!
# Tests for open-shop scheduling with release dates
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesReleaseMakespan

open BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MultipurposeFlowShopPrecedenceMakespan (completionTime StagesWellFormed)
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)

private abbrev Instance := MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanInstance
private abbrev Feasible := MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanFeasible

private def feasibleShop : Instance :=
  ((2, [[0], [0, 1]], [[2, 1], [0, 2]], 6), [1, 4])

private def start (j : Job feasibleShop.1) (s : Stage feasibleShop.1) : ℕ :=
  if j.val = 0 then if s.val = 0 then 1 else 3 else 4

private theorem feasibleShop_ok : WellFormed feasibleShop ∧ Feasible feasibleShop := by
  constructor
  · unfold WellFormed MultiprocessorTaskOpenShopTwoMachinesTotalCompletion.WellFormed
      StagesWellFormed
    decide
  · refine ⟨start, ?_, ?_, ?_⟩
    · unfold MultiprocessorTaskOpenShopPrecedenceMakespan.IsMPTOpenShopSchedule
      refine ⟨by decide, ?_⟩
      intro j s k t hne hshare
      clear hshare
      revert j s k t
      decide
    · decide
    · unfold completionTime
      decide

private abbrev machineConflict : Instance :=
  ((2, [[0, 1]], [[2], [2]], 3), [1, 1])

private abbrev jobConflict : Instance :=
  ((2, [[0], [1]], [[2, 2]], 3), [1])

private theorem end_le {i : Instance} {σ : Job i.1 → Stage i.1 → ℕ}
    (h : ∀ j, completionTime (processingTime i.1) σ j ≤ i.1.2.2.2)
    (j : Job i.1) (s : Stage i.1) : σ j s + processingTime i.1 j s ≤ i.1.2.2.2 :=
  (Finset.le_sup (s := Finset.univ) (f := fun s => σ j s + processingTime i.1 j s)
    (Finset.mem_univ s)).trans (h j)

private theorem machineConflict_no : ¬ Feasible machineConflict := by
  rintro ⟨σ, hd, hr, hk⟩
  have h₀ : σ 0 0 + 2 ≤ 3 := end_le hk 0 0
  have h₁ : σ 1 0 + 2 ≤ 3 := end_le hk 1 0
  have r₀ : 1 ≤ σ 0 0 := hr 0 0
  have r₁ : 1 ≤ σ 1 0 := hr 1 0
  have hd' : Disjoint (Finset.Ico (σ 0 0) (σ 0 0 + 2)) (Finset.Ico (σ 1 0) (σ 1 0 + 2)) :=
    hd.2 0 0 1 0 (by decide) ⟨0, by decide, by decide⟩
  have hfirst : 1 ∈ Finset.Ico (σ 0 0) (σ 0 0 + 2) := Finset.mem_Ico.mpr (by omega)
  have hsecond : 1 ∈ Finset.Ico (σ 1 0) (σ 1 0 + 2) := Finset.mem_Ico.mpr (by omega)
  exact Finset.disjoint_left.mp hd' hfirst hsecond

private theorem jobConflict_no : ¬ Feasible jobConflict := by
  rintro ⟨σ, hd, hr, hk⟩
  have h₀ : σ 0 0 + 2 ≤ 3 := end_le hk 0 0
  have h₁ : σ 0 1 + 2 ≤ 3 := end_le hk 0 1
  have r₀ : 1 ≤ σ 0 0 := hr 0 0
  have r₁ : 1 ≤ σ 0 1 := hr 0 1
  have hd' : Disjoint (Finset.Ico (σ 0 0) (σ 0 0 + 2)) (Finset.Ico (σ 0 1) (σ 0 1 + 2)) :=
    hd.1 0 0 1 (by decide)
  have hfirst : 1 ∈ Finset.Ico (σ 0 0) (σ 0 0 + 2) := Finset.mem_Ico.mpr (by omega)
  have hsecond : 1 ∈ Finset.Ico (σ 0 1) (σ 0 1 + 2) := Finset.mem_Ico.mpr (by omega)
  exact Finset.disjoint_left.mp hd' hfirst hsecond

private def repeatedSet : Instance :=
  ((2, [[0, 1], [1, 0]], [[2, 2]], 10), [1])

private def missingRelease : Instance :=
  ((2, [[0], [1]], [[2, 2]], 10), [])

private theorem repeatedSet_invalid : ¬ WellFormed repeatedSet := by
  intro h
  have hd : ¬ ([[0, 1], [1, 0]].map (List.toFinset (α := ℕ))).Nodup := by decide
  exact hd h.1.2.1.2.2

private theorem missingRelease_invalid : ¬ WellFormed missingRelease :=
  fun h => (by decide : (0 : ℕ) ≠ 1) h.2

/-- The polynomial-time verifier has a bounded witness for the feasible shop and has none
for these machine conflicts, job conflicts, malformed instances, or truncated bitstrings. -/
example :
    ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool), Cslib.Complexity.IsPolyTime v ∧
      (∃ w, w.length ≤ p.eval (bitEncode feasibleShop).length ∧
        v (bitEncode feasibleShop, w) = true) ∧
      (∀ i ∈ [machineConflict, jobConflict, repeatedSet, missingRelease],
        ¬ ∃ w, w.length ≤ p.eval (bitEncode i).length ∧ v (bitEncode i, w) = true) ∧
      ¬ ∃ w, w.length ≤ p.eval 1 ∧ v ([true], w) = true := by
  obtain ⟨p, v, hv, hspec⟩ := multiprocessorTaskOpenShopTwoMachinesReleaseMakespan_mem_NP
  have spec (i : Instance) :
      (∃ w, w.length ≤ p.eval (bitEncode i).length ∧ v (bitEncode i, w) = true) ↔
        WellFormed i ∧ Feasible i := by
    simpa [multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec, bitDecode_bitEncode] using
      (hspec (bitEncode i)).symm
  refine ⟨p, v, hv, (spec _).2 feasibleShop_ok, ?_, ?_⟩
  · intro i hi h
    have ok := (spec i).1 h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact machineConflict_no ok.2
    · exact jobConflict_no ok.2
    · exact repeatedSet_invalid ok.1
    · exact missingRelease_invalid ok.1
  · have h : bitDecode (α := Instance) [true] = none := rfl
    simpa [multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec, h] using
      (hspec [true]).symm

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesReleaseMakespan
