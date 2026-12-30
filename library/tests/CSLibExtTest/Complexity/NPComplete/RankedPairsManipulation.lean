/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RankedPairsManipulation
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

/-! # Tests for ranked-pairs manipulation with one additional ballot -/

namespace CSLibExtTest.Complexity.NPComplete.RankedPairsManipulation

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.RankedPairsManipulation
open MetaMathlibExt.Complexity.NPComplete.SecondOrderCopelandManipulation
  (SecondOrderCopelandManipulationInstance WellFormed Candidate)

private abbrev lone : SecondOrderCopelandManipulationInstance := ([2], [], 2)

-- The preferred candidate's field ends in false, a noncanonical spelling of 2.
private def alt : List Bool := delimit (bitEncode lone.1) ++ (delimit [] ++ [false])

private theorem lone_win : rankedPairsManipulationDec alt = true := by
  have hd : bitDecode alt = some lone := by decide +kernel
  have one (a b : Candidate lone) : a = b := Subtype.ext (by
    have h := a.2
    have k := b.2
    simp only [lone, List.mem_singleton] at h k
    exact h.trans k.symm)
  simp only [rankedPairsManipulationDec, hd, decide_eq_true_eq]
  exact ⟨by unfold WellFormed lone; decide, by simp,
    fun _ => ⟨fun _ _ => False, fun _ h => h, fun h _ => h, fun h => (h (one _ _)).elim⟩,
    fun k => Fin.elim0 k, [], ⟨by simp, by simp, fun a b h => (h (one a b)).elim, by simp⟩,
    fun a h => (h (one a _)).elim⟩

-- The same verifier must handle both an alternative encoding and a truncated input.
example : alt ≠ bitEncode lone ∧ ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    IsPolyTime v ∧ (∃ w : List Bool, w.length ≤ p.eval alt.length ∧ v (alt, w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval 1 ∧ v ([true], w) = true := by
  obtain ⟨p, v, hp, hv⟩ := rankedPairsManipulation_npComplete.1
  refine ⟨by decide +kernel, p, v, hp, (hv alt).mp lone_win, fun h => ?_⟩
  have bad := (hv [true]).mpr h
  have hd : bitDecode (α := SecondOrderCopelandManipulationInstance) [true] = none := rfl
  simp [rankedPairsManipulationDec, hd] at bad

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec rankedPairsManipulationDec :=
  rankedPairsManipulation_npComplete.2 _ MetaMathlibExt.cook_levin_SAT_np_complete.1

end CSLibExtTest.Complexity.NPComplete.RankedPairsManipulation
