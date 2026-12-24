/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.TFSigma2P

/-! Boundary tests for balance, totality and verification in `TFSigma2P`. -/

open Cslib.SearchProblemsWanted Cslib.Complexity MetaMathlibExt.BitstringEncoding

-- Even though the empty answer always works, there are longer answers than any fixed bound.
example : (fun _ _ => true : SearchRel) ∉ TFSigma2P := by
  intro hmem
  obtain ⟨p, h⟩ := ((mem_tfSigma2P_iff _).mp hmem).2.1
  have hlong := h [] (List.replicate (p.eval 0 + 1) false) rfl
  simp at hlong

-- The empty input cannot be omitted, even when all the other inputs have short answers.
example : (fun x y => !x.isEmpty && y.isEmpty : SearchRel) ∉ TFSigma2P := by
  intro hmem
  obtain ⟨_, hnil⟩ := ((mem_tfSigma2P_iff _).mp hmem).1 []
  contradiction

-- The coNP language tests all pairs and rejects a malformed code.
example (R : SearchRel) (h : R ∈ TFSigma2P) :
    ∃ L ∈ coNP, L [] = false ∧ ∀ x y, L (bitEncode (x, y)) = R x y := by
  refine ⟨_, ((mem_tfSigma2P_iff R).mp h).2.2, rfl, ?_⟩
  intro x y
  simp
