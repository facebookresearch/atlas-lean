/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.Norinori
import CSLibExt.Complexity.NPComplete.Norinori.Dense
import CSLibExt.Complexity.NPComplete.Norinori.Verifier

/-! # Boundary cases for the Norinori reduction and verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.Norinori

open Reduction Cslib.Complexity.DenseSAT

example : Cslib.Complexity.NPComplete norinoriDec := norinori_npComplete

-- A trailing unterminated clause contributes no constraint, even with a dangling bit.
example : NorinoriFeasible (make 4 (Code.slots [true, false, true])) := by
  apply (correct (by decide : 0 < 4)).2.mpr
  apply (Code.slots_iff [true, false, true]).mpr
  exact ⟨[], by simp [cnfSat, decodeCNF, decodeAux]⟩

-- A terminated empty clause must be rejected, not treated as padding.
example : ¬NorinoriFeasible (make 3 (Code.slots [false, false])) := by
  intro h
  obtain ⟨a, ha⟩ := (Code.slots_iff [false, false]).mp ((correct (by decide : 0 < 3)).2.mp h)
  have hnil : clauseSat [] a := ha [] (by simp [decodeCNF, decodeAux])
  simp [clauseSat] at hnil

-- One variable, required both false and true. A single change of signal cannot solve
-- every copy of the two rows.
example : ¬NorinoriFeasible (make 2 (fun i j => if j = 0 then some (i != 0) else none)) := by
  intro h
  obtain ⟨a, ha⟩ := (correct (by decide : 0 < 2)).2.mp h
  obtain ⟨j, _, hj⟩ := ha 0 (by decide)
  obtain ⟨k, _, hk⟩ := ha 1 (by decide)
  dsimp only at hj hk
  split at hj <;> split at hk <;> grind

-- Zero-length dimensions cannot certify even the empty input.
example : ¬Verifier.accepts [] [] := by
  intro h
  have : 0 < Verifier.height [] := h.2.1.1
  exact (by decide : ¬0 < Verifier.height []) this

end MetaMathlibExt.Complexity.NPComplete.Norinori
