/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SimultaneousIncongruencesDefs

/-!
# Tests for SIMULTANEOUS INCONGRUENCES definitions

Tests covered in this file:
- Round-trip acceptance characterization on encoded instances.
- Empty instance (well-formed and feasible, accepted).
- Nonempty feasible instance `[(1, 2), (1, 3)]` (accepted).
- Single-pair infeasible boundary instance `[(1, 1)]` (well-formed, rejected).
- Multi-pair infeasible covering instance `[(1, 2), (2, 2)]` (well-formed, rejected).
- Malformed instances with zero residue `[(0, 2)]`, zero modulus `[(0, 0)]`, and `a > b`
  `[(3, 2)]` (all rejected).
- Undecodable truncated bitstring `[true]` (rejected).
-/

namespace CSLibExtTest.Complexity.NPComplete.SimultaneousIncongruencesDefs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.SimultaneousIncongruences

/-- The decision problem accepts an encoded instance iff it is well-formed and feasible. -/
example (i : SimultaneousIncongruencesInstance) :
    simultaneousIncongruencesDec (bitEncode i) = true ↔
      WellFormed i ∧ SimultaneousIncongruencesFeasible i := by
  simp [simultaneousIncongruencesDec, bitDecode_bitEncode]

/-- The empty instance is well-formed and feasible (`x = 0`), so it is accepted. -/
example :
    simultaneousIncongruencesDec (bitEncode ([] : SimultaneousIncongruencesInstance)) = true := by
  have hw : WellFormed ([] : SimultaneousIncongruencesInstance) := by simp [WellFormed]
  have hf : SimultaneousIncongruencesFeasible ([] : SimultaneousIncongruencesInstance) :=
    ⟨0, by simp⟩
  simp [simultaneousIncongruencesDec, bitDecode_bitEncode, hw, hf]

/-- The instance `[(1, 2), (1, 3)]` is satisfied by `x = 2`, so it is accepted. -/
example :
    simultaneousIncongruencesDec
      (bitEncode ([(1, 2), (1, 3)] : SimultaneousIncongruencesInstance)) = true := by
  have hw : WellFormed ([(1, 2), (1, 3)] : SimultaneousIncongruencesInstance) := by
    unfold WellFormed; decide
  have hf : SimultaneousIncongruencesFeasible
      ([(1, 2), (1, 3)] : SimultaneousIncongruencesInstance) := by
    refine ⟨2, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> unfold Int.ModEq <;> decide
  simp [simultaneousIncongruencesDec, bitDecode_bitEncode, hw, hf]

/-- The boundary pair `(1, 1)` forbids every integer modulo `1`, so it is well-formed and
rejected. -/
example :
    WellFormed ([(1, 1)] : SimultaneousIncongruencesInstance) ∧
      simultaneousIncongruencesDec
        (bitEncode ([(1, 1)] : SimultaneousIncongruencesInstance)) = false := by
  have hw : WellFormed ([(1, 1)] : SimultaneousIncongruencesInstance) := by
    unfold WellFormed; decide
  have hf : ¬ SimultaneousIncongruencesFeasible
      ([(1, 1)] : SimultaneousIncongruencesInstance) := by
    rintro ⟨x, hx⟩
    exact hx (1, 1) (by simp) (by unfold Int.ModEq; simp)
  exact ⟨hw, by simp [simultaneousIncongruencesDec, bitDecode_bitEncode, hf]⟩

/-- The pairs `(1, 2)` and `(2, 2)` cover both residue classes modulo `2`, so the instance is
well-formed and rejected. -/
example :
    WellFormed ([(1, 2), (2, 2)] : SimultaneousIncongruencesInstance) ∧
      simultaneousIncongruencesDec
        (bitEncode ([(1, 2), (2, 2)] : SimultaneousIncongruencesInstance)) = false := by
  have hw : WellFormed ([(1, 2), (2, 2)] : SimultaneousIncongruencesInstance) := by
    unfold WellFormed; decide
  have hf : ¬ SimultaneousIncongruencesFeasible
      ([(1, 2), (2, 2)] : SimultaneousIncongruencesInstance) := by
    rintro ⟨x, hx⟩
    have h1 := hx (1, 2) (by simp)
    have h2 := hx (2, 2) (by simp)
    unfold Int.ModEq at h1 h2
    push_cast at h1 h2
    omega
  exact ⟨hw, by simp [simultaneousIncongruencesDec, bitDecode_bitEncode, hf]⟩

/-- Malformed instances (zero residue, zero modulus, or `a > b`) are rejected. -/
example :
    simultaneousIncongruencesDec
        (bitEncode ([(0, 2)] : SimultaneousIncongruencesInstance)) = false ∧
      simultaneousIncongruencesDec
        (bitEncode ([(0, 0)] : SimultaneousIncongruencesInstance)) = false ∧
      simultaneousIncongruencesDec
        (bitEncode ([(3, 2)] : SimultaneousIncongruencesInstance)) = false := by
  have h1 : ¬ WellFormed ([(0, 2)] : SimultaneousIncongruencesInstance) := by
    unfold WellFormed; decide
  have h2 : ¬ WellFormed ([(0, 0)] : SimultaneousIncongruencesInstance) := by
    unfold WellFormed; decide
  have h3 : ¬ WellFormed ([(3, 2)] : SimultaneousIncongruencesInstance) := by
    unfold WellFormed; decide
  simp [simultaneousIncongruencesDec, bitDecode_bitEncode, h1, h2, h3]

/-- A lone continuation bit is a truncated encoding and is rejected. -/
example : simultaneousIncongruencesDec [true] = false := by
  have h : bitDecode (α := SimultaneousIncongruencesInstance) [true] = none := rfl
  simp [simultaneousIncongruencesDec, h]

end CSLibExtTest.Complexity.NPComplete.SimultaneousIncongruencesDefs
