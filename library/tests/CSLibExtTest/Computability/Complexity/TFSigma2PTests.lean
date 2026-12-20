/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.TFSigma2P

/-! Boundary tests for the totality and verifier clauses of `TFSigma2P`. -/

open Cslib.SearchProblemsWanted Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

-- Allow arbitrarily long answers as long as there is a short one, even with bound zero.
example : (fun _ _ => true : SearchRel) ∈ TFSigma2P := by
  rw [mem_tfSigma2P_iff]
  refine ⟨0, fun _ => true, polyEncoded (polyConst [true]) (fun _ => rfl), ?_, ?_⟩
  · exact fun _ => ⟨[], Nat.zero_le _, rfl⟩
  · exact fun _ _ => ⟨fun _ _ _ => rfl, fun _ => rfl⟩

-- Even the empty input must have a solution.
example : (fun x _ => !x.isEmpty : SearchRel) ∉ TFSigma2P := by
  intro hmem
  obtain ⟨_, _, _, h, _⟩ := (mem_tfSigma2P_iff _).mp hmem
  obtain ⟨_, _, hnil⟩ := h []
  contradiction

-- The test applies to all candidates, and the challenge length depends on x alone.
example (R : SearchRel) (h : R ∈ TFSigma2P) :
    ∃ p : Polynomial ℕ, ∃ V : List Bool × List Bool × List Bool → Bool,
      ∀ x y, R x y = false ↔ ∃ z : List Bool, z.length = p.eval x.length ∧ V (x, y, z) = false := by
  obtain ⟨p, V, _, _, hv⟩ := (mem_tfSigma2P_iff R).mp h
  refine ⟨p, V, fun x y => ?_⟩
  simpa using not_congr (hv x y)
