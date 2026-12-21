/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DeadlockPotentialMemNP

/-! # Testing the verifier provided by DEADLOCK POTENTIAL membership -/

namespace CSLibExtTest.Complexity.NPComplete.DeadlockPotentialMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DeadlockPotential

-- Two processes, each acquiring two units in stages before releasing them. The first step of
-- process 1 is already in the history. Running process 0 once blocks both second steps.
private def shared : DeadlockPotentialInstance :=
  ([2], [[[(2, 1)], [(1, 0)], [(0, 2)]], [[(1, 0)], [(1, 0)], [(0, 2)]]], [1])

private theorem accepted : deadlockPotentialDec (bitEncode shared) = true := by
  simp only [deadlockPotentialDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed IsLegal; decide, [0], by unfold IsDeadlocked IsLegal; decide⟩

-- The same deadlocked prefix does not suffice if another process is illegal on its own.
private def malformed : DeadlockPotentialInstance :=
  ([2], shared.2.1 ++ [[[(3, 0)]]], [1, 0])

private theorem rejected : deadlockPotentialDec (bitEncode malformed) = false := by
  simp only [deadlockPotentialDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  have h : ¬WellFormed malformed := by unfold WellFormed IsLegal; decide
  exact fun hc => h hc.1

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode shared).length ∧
      V (bitEncode shared, w) = true) ∧
    (∀ x ∈ [bitEncode malformed, [true]], ∀ w : List Bool, w.length ≤ p.eval x.length →
      V (x, w) = false) := by
  obtain ⟨p, V, ht, hv⟩ := deadlockPotential_mem_NP
  refine ⟨p, V, ht, (hv _).mp accepted, fun x hx w hw => ?_⟩
  have hno : deadlockPotentialDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact rejected
    · have he : bitDecode (α := DeadlockPotentialInstance) [true] = none := rfl
      simp [deadlockPotentialDec, he]
  cases he : V (x, w) with
  | false => rfl
  | true => exact (Bool.false_ne_true (hno.symm.trans ((hv _).mpr ⟨w, hw, he⟩))).elim

end CSLibExtTest.Complexity.NPComplete.DeadlockPotentialMemNP
