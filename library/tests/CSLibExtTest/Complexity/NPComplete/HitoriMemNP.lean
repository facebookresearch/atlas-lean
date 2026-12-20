/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HitoriMemNP

/-!
# Boundary cases for HITORI membership

The same verifier must accept a short witness for a noncanonical one-cell grid and reject
short witnesses for a ragged grid and a truncated frame.
-/

namespace CSLibExtTest.Complexity.NPComplete.HitoriMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Hitori

-- The noncanonical payload `[false]` codes 2 rather than 0.
private def singletonGrid := delimit (delimit [false])
private def ragged := bitEncode ([[0], [0, 1]] : HitoriInstance)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval singletonGrid.length ∧ R (singletonGrid, w) = true) ∧
    (∀ x ∈ [ragged, [true]], ∀ w, w.length ≤ p.eval x.length → R (x, w) = false) := by
  obtain ⟨p, R, hR, spec⟩ := hitori_mem_NP
  refine ⟨p, R, hR, (spec _).mp ?_, ?_⟩
  · have hd : bitDecode (α := HitoriInstance) singletonGrid = some [[2]] := rfl
    simp only [hitoriDec, hd, decide_eq_true_eq]
    have uniq (x y : Cell [[2]]) : x = y := Subsingleton.elim (α := Fin 1 × Fin 1) x y
    refine ⟨by unfold WellFormed; decide, fun _ => false, fun x y h => (h (uniq x y)).elim,
      by simp, ?_⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨(⟨0, by decide⟩, ⟨0, by decide⟩), rfl⟩, fun y => ?_⟩
    exact (Subtype.ext (uniq _ y.val)) ▸ SimpleGraph.Reachable.refl _
  · intro x hx w hw
    apply Bool.eq_false_iff.mpr
    intro hr
    have h := (spec x).mpr ⟨w, hw, hr⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp [ragged, hitoriDec, bitDecode_bitEncode, WellFormed, cols] at h
    · exact Bool.false_ne_true (show false = true from h)

end CSLibExtTest.Complexity.NPComplete.HitoriMemNP
