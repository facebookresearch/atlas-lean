/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardinessDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength IsMPMJobShopSchedule
  MPMWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MultiPurposeUnitJobShopWeightedTardinessInstance) :
    multiPurposeUnitJobShopWeightedTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiPurposeUnitJobShopWeightedTardinessFeasible i := by
  simp [multiPurposeUnitJobShopWeightedTardinessDec, bitDecode_bitEncode]

/-- The operation of the one-operation job `j`. -/
private abbrev op (i : MPMJobShopInstance) (j : Fin i.2.1.length)
    (h : 0 < (i.2.1.get j).length) : Operation i :=
  ⟨j, ⟨0, h⟩⟩

/-- Two unit operations that may only use machine `1` do not overlap in an MPM schedule. -/
private theorem shared_machine (i : MPMJobShopInstance) (a σ : Operation i → ℕ)
    (h : IsMPMJobShopSchedule i a σ) (t t' : Operation i) (hne : t ≠ t')
    (ht : MultiPurposeJobShopThreeJobs.eligible i t = [1])
    (ht' : MultiPurposeJobShopThreeJobs.eligible i t' = [1])
    (lt : opLength i t = 1) (lt' : opLength i t' = 1) :
    σ t + 1 ≤ σ t' ∨ σ t' + 1 ≤ σ t := by
  have ma := h.1 t
  have mb := h.1 t'
  rw [ht, List.mem_singleton] at ma
  rw [ht', List.mem_singleton] at mb
  have := h.2.1 t t' hne (ma.trans mb.symm) (by omega) (by omega)
  rwa [lt, lt'] at this

/-- Two unit jobs that both need machine `1`, due at `1` with weight `1`; bound `K`. -/
private abbrev clash (K : ℕ) : MultiPurposeUnitJobShopWeightedTardinessInstance :=
  ((2, [[(1, [1])], [(1, [1])]], K), [(1, 1), (1, 1)])

/-- Back to back on machine `1`, the second job is late by `1`. -/
private theorem clash_one : MultiPurposeUnitJobShopWeightedTardinessFeasible (clash 1) :=
  ⟨fun _ => 1, fun t => t.1, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    fun j => j + 1, by unfold opLength; decide, by decide⟩

/-- One job completes at `2` or later, past its due date `1`, so the tardiness is positive. -/
private theorem clash_zero : ¬ MultiPurposeUnitJobShopWeightedTardinessFeasible (clash 0) := by
  rintro ⟨a, σ, h, C, hC, hK⟩
  have := shared_machine (clash 0).1 a σ h (op (clash 0).1 ⟨0, by decide⟩ (by decide))
    (op (clash 0).1 ⟨1, by decide⟩ (by decide)) (by decide) rfl rfl rfl rfl
  have c0 := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have c1 := hC ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  have hs := Finset.sum_le_sum_of_subset
    (f := fun j : Fin (clash 0).1.2.1.length =>
      ((clash 0).2.getD j (0, 0)).2 * (C j - ((clash 0).2.getD j (0, 0)).1))
    (Finset.subset_univ {⟨0, by decide⟩, ⟨1, by decide⟩})
  rw [Finset.sum_pair (by decide)] at hs
  change 1 * (C _ - 1) + 1 * (C _ - 1) ≤ _ at hs
  change C _ = σ _ + 1 at c0 c1
  change _ ≤ 0 at hK
  dsimp only [op] at *
  omega

/-- An early job adds no tardiness: one job due at `5` completes at `1` with bound `0`. -/
private theorem early : MultiPurposeUnitJobShopWeightedTardinessFeasible
    ((2, [[(1, [2])]], 0), [(5, 3)]) :=
  ⟨fun _ => 2, fun _ => 0, by
    unfold IsMPMJobShopSchedule MultiPurposeJobShopThreeJobs.eligible opLength; decide,
    fun _ => 1, by unfold opLength; decide, by decide⟩

/-- The decision problem accepts `clash 1` and the early job. -/
example : multiPurposeUnitJobShopWeightedTardinessDec (bitEncode (clash 1)) = true ∧
    multiPurposeUnitJobShopWeightedTardinessDec (bitEncode (((2, [[(1, [2])]], 0), [(5, 3)]) :
      MultiPurposeUnitJobShopWeightedTardinessInstance)) = true := by
  have hw : WellFormed (clash 1) := by unfold WellFormed MPMWellFormed; decide
  have hw' : WellFormed (((2, [[(1, [2])]], 0), [(5, 3)]) :
      MultiPurposeUnitJobShopWeightedTardinessInstance) := by
    unfold WellFormed MPMWellFormed; decide
  exact ⟨by simp [multiPurposeUnitJobShopWeightedTardinessDec, bitDecode_bitEncode, hw, clash_one],
    by simp [multiPurposeUnitJobShopWeightedTardinessDec, bitDecode_bitEncode, hw', early]⟩

/-- It rejects the encoding of the well-formed instance `clash 0`. -/
example : WellFormed (clash 0) ∧
    multiPurposeUnitJobShopWeightedTardinessDec (bitEncode (clash 0)) = false := by
  refine ⟨by unfold WellFormed MPMWellFormed; decide, ?_⟩
  simp [multiPurposeUnitJobShopWeightedTardinessDec, bitDecode_bitEncode, clash_zero]

/-- Malformed: one `(d, w)` pair for two jobs, or an operation of length `2`. -/
example : ¬ WellFormed (((2, [[(1, [1])], [(1, [2])]], 0), [(1, 1)]) :
      MultiPurposeUnitJobShopWeightedTardinessInstance) ∧
    ¬ WellFormed (((2, [[(2, [1])]], 0), [(1, 1)]) :
      MultiPurposeUnitJobShopWeightedTardinessInstance) := by
  unfold WellFormed MPMWellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiPurposeUnitJobShopWeightedTardinessDec [true] = false := by
  have h : bitDecode (α := MultiPurposeUnitJobShopWeightedTardinessInstance) [true] = none := rfl
  simp [multiPurposeUnitJobShopWeightedTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness
