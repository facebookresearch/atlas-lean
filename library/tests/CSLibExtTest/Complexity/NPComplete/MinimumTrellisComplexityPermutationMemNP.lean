/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumTrellisComplexityPermutationMemNP
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Boundary cases for the trellis verifier

Use a single verifier for an empty coordinate set, a generator with no rows, a nonzero
repeated column, a zero bound, a malformed row and a truncated bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumTrellisComplexityPermutationMemNP

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumTrellisComplexityPermutation

private abbrev Inst := MinimumTrellisComplexityPermutationInstance

private def accepts (i : Inst) := minimumTrellisComplexityPermutationDec (bitEncode i) = true

private theorem accepts_iff (i : Inst) :
    accepts i ↔ WellFormed i ∧ MinimumTrellisComplexityPermutationFeasible i := by
  simp [accepts, minimumTrellisComplexityPermutationDec, bitDecode_bitEncode]

-- A single row gives every prefix rank at most one, and no suffix outranks the entire code.
private theorem oneRow : accepts (2, [[true, true]], 1) := by
  let i : Inst := (2, [[true, true]], 1)
  refine (accepts_iff i).mpr ⟨by unfold WellFormed i; decide, Equiv.refl _, fun t _ _ => ?_⟩
  have h (S : Set (Fin i.1)) : coordRank i S ≤ 1 := by
    unfold coordRank Set.finrank
    exact (Submodule.finrank_le _).trans (by simp [i])
  exact Nat.add_le_add (h _) (Set.finrank_mono (Set.image_mono (Set.subset_univ _)))

private theorem noRows (n : ℕ) : accepts (n, [], 1) := by
  refine (accepts_iff _).mpr ⟨by simp [WellFormed], Equiv.refl _, fun t _ _ => ?_⟩
  have h (S : Set (Fin n)) : coordRank (n, [], 1) S = 0 := by
    unfold coordRank Set.finrank
    exact Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans (by simp))
  simp [h]

example (n : ℕ) : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∀ i ∈ ([(0, [[]], 1), (n, [], 1), (2, [[true, true]], 1)] : List Inst),
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w)) ∧
    ∀ x ∈ [[true], bitEncode ((n, [], 0) : Inst), bitEncode ((2, [[false]], 1) : Inst)],
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, spec⟩ := minimumTrellisComplexityPermutation_mem_NP
  refine ⟨p, R, hR, ?_, ?_⟩
  · intro i hi
    apply (spec _).mp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · refine (accepts_iff _).mpr ⟨by unfold WellFormed; decide, Equiv.refl _, ?_⟩
      intro t ht h
      change t ≤ 0 at h
      omega
    · exact noRows n
    · exact oneRow
  · intro x hx w hw
    rw [← Bool.not_eq_true]
    intro h
    have acc := (spec _).mpr ⟨w, hw, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Bool.false_ne_true acc
    · exact (Nat.lt_irrefl 0) ((accepts_iff _).mp acc).1.2
    · have bad := ((accepts_iff _).mp acc).1.1 [false] (by simp)
      contradiction

end CSLibExtTest.Complexity.NPComplete.MinimumTrellisComplexityPermutationMemNP
