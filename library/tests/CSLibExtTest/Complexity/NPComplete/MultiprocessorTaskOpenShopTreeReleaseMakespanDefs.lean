/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeReleaseMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeReleaseMakespan

open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopPrecedenceSchedule)
open MultiprocessorTaskFlowShopTreeReleaseMakespan
  (MultiprocessorTaskFlowShopTreeReleaseMakespanInstance releaseDate WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MultiprocessorTaskFlowShopTreeReleaseMakespanInstance) :
    multiprocessorTaskOpenShopTreeReleaseMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiprocessorTaskOpenShopTreeReleaseMakespanFeasible i := by
  simp [multiprocessorTaskOpenShopTreeReleaseMakespanDec, bitDecode_bitEncode]

/-- No pairs give no precedence cycle. -/
private theorem precWellFormed_nil (n : ℕ) : UnitFlowShopPrecedenceMakespan.PrecWellFormed n [] :=
  ⟨by simp, fun j h => by
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
    simp [UnitFlowShopPrecedenceMakespan.Prec] at hc⟩

/-- No pairs form a tree. -/
private theorem tree_nil (n : ℕ) : MultiprocessorTaskFlowShopTreeLateness.IsTreePrecedence n [] :=
  Or.inl fun j a b h _ => by
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h.1
    simp [UnitFlowShopPrecedenceMakespan.Prec] at hc

/-- One unit job using machine `0`, released at `r`, and the bound `K`. -/
private abbrev one (r K : ℕ) : MultiprocessorTaskFlowShopTreeReleaseMakespanInstance :=
  (1, [[0]], [([1], r)], [], K)

/-- `one r K` is well formed. -/
private theorem one_wellFormed (r K : ℕ) : WellFormed (one r K) := by
  refine ⟨?_, ?_, ?_, precWellFormed_nil 1, tree_nil 1⟩
  · dsimp only [one, MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed]; decide
  · dsimp only [one]; decide
  · dsimp only [one, UnitFlowShopPrecedenceMakespan.UnitJobs]; simp

/-- The single schedule `σ = 0` of one unit job. -/
private theorem one_schedule :
    IsMPTOpenShopPrecedenceSchedule (n := 1) [[0]] [] (fun _ _ => 0) := by
  have hs : ∀ x y : Fin [[0]].length, x = y := by decide
  have hj : ∀ x y : Fin 1, x = y := by decide
  refine ⟨⟨fun i s s' h => absurd (hs s s') h, fun i s i' s' h _ => absurd (by
    rw [hj i i', hs s s']) h⟩, fun i k hp => by simp [UnitFlowShopPrecedenceMakespan.Prec] at hp⟩

/-- Released at `0`, the job completes at `1`. -/
private theorem one_feasible : MultiprocessorTaskOpenShopTreeReleaseMakespanFeasible (one 0 1) :=
  ⟨fun _ _ => 0, one_schedule, by unfold releaseDate; decide, by unfold completionTime; decide⟩

/-- Released at `1`, the job completes at `2` or later. -/
private theorem late_infeasible :
    ¬ MultiprocessorTaskOpenShopTreeReleaseMakespanFeasible (one 1 1) := by
  rintro ⟨σ, -, hr, hK⟩
  have c0 : σ 0 0 + 1 ≤ completionTime (fun _ _ => 1) σ 0 :=
    Finset.le_sup (f := fun s => σ 0 s + 1) (Finset.mem_univ 0)
  have r0 : 1 ≤ σ 0 0 := hr 0 0
  have k0 : completionTime (fun _ _ => 1) σ 0 ≤ 1 := hK 0
  omega

/-- The decision problem accepts the encoding of `one 0 1`. -/
example : multiprocessorTaskOpenShopTreeReleaseMakespanDec (bitEncode (one 0 1)) = true := by
  simp [multiprocessorTaskOpenShopTreeReleaseMakespanDec, bitDecode_bitEncode, one_wellFormed,
    one_feasible]

/-- It rejects the encoding of the well-formed instance `one 1 1`. -/
example : WellFormed (one 1 1) ∧
    multiprocessorTaskOpenShopTreeReleaseMakespanDec (bitEncode (one 1 1)) = false :=
  ⟨one_wellFormed _ _, by
    simp [multiprocessorTaskOpenShopTreeReleaseMakespanDec, bitDecode_bitEncode,
      late_infeasible]⟩

/-- In an open shop a job's two operations may run in either order, but not at once. -/
example : MultiprocessorTaskOpenShopPrecedenceMakespan.IsMPTOpenShopSchedule (n := 1)
      [[0], [1]] (fun _ _ => 1) (fun _ s => 1 - s) ∧
    ¬ MultiprocessorTaskOpenShopPrecedenceMakespan.IsMPTOpenShopSchedule (n := 1)
      [[0], [1]] (fun _ _ => 1) (fun _ _ => 0) := by
  have hs : ∀ s : Fin [[0], [1]].length, s = 0 ∨ s = 1 := by decide
  have hj : ∀ x y : Fin 1, x = y := by decide
  refine ⟨⟨by decide, fun i s i' s' hne ⟨k, h1, h2⟩ => ?_⟩, fun h => ?_⟩
  · rw [hj i i'] at hne
    rcases hs s with rfl | rfl <;> rcases hs s' with rfl | rfl
    · exact absurd rfl hne
    · simp at h1 h2; omega
    · simp at h1 h2; omega
    · exact absurd rfl hne
  · exact absurd (h.1 0 0 1 (by decide)) (by decide)

/-- Malformed: a processing time `2`. The feasibility predicate uses unit times and accepts the
instance; `WellFormed` rejects it. -/
example : MultiprocessorTaskOpenShopTreeReleaseMakespanFeasible (1, [[0]], [([2], 0)], [], 1) ∧
    ¬ WellFormed ((1, [[0]], [([2], 0)], [], 1) :
      MultiprocessorTaskFlowShopTreeReleaseMakespanInstance) := by
  refine ⟨⟨fun _ _ => 0, one_schedule, by unfold releaseDate; decide, by
    unfold completionTime; decide⟩, fun h => absurd h.2.2.1 ?_⟩
  unfold UnitFlowShopPrecedenceMakespan.UnitJobs; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiprocessorTaskOpenShopTreeReleaseMakespanDec [true] = false := by
  have h : bitDecode (α := MultiprocessorTaskFlowShopTreeReleaseMakespanInstance) [true] = none :=
    rfl
  simp [multiprocessorTaskOpenShopTreeReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeReleaseMakespan
