/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.BooleanGapTwoCSP
import Mathlib.Tactic.NormNum

namespace CSLibExtTest.BooleanGapTwoCSP

open MetaMathlibExt.Complexity.BooleanGapTwoCSP
open MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification
open MetaMathlibExt.BitstringEncoding

private def sparse : CSPInstance :=
  (2 ^ 150, 2, [(2 ^ 149, 2 ^ 149, [(1, 1), (1, 1)])])

private theorem sparse_sat : sparse ∈ satisfiable_instances := by
  have hb : boolean_instance sparse := by
    norm_num [boolean_instance, CSPWellFormed, sparse]
  let a : Fin sparse.1 → Fin sparse.2.1 := fun _ => (1 : Fin 2)
  let z : ℕ × ℕ × List (ℕ × ℕ) := (2 ^ 149, 2 ^ 149, [(1, 1), (1, 1)])
  have hz : cspConstraintSat sparse a z := ⟨by decide, by decide, List.mem_cons_self⟩
  have hc : sparse.2.2 = [z] := rfl
  exact ⟨hb, a, by simp [cspVal, hc, hz]⟩

private def inconsistent : CSPInstance := (1, 2, [(0, 0, [(0, 1), (1, 0)])])

private theorem inconsistent_gap : inconsistent ∈ gap_no_instances (fun _ => 1) := by
  refine ⟨by norm_num [boolean_instance, CSPWellFormed, inconsistent]; omega, ?_⟩
  intro a
  have hn : ¬cspConstraintSat inconsistent a (0, 0, [(0, 1), (1, 0)]) := by
    simp [cspConstraintSat, inconsistent]
    omega
  have hc : inconsistent.2.2 = [(0, 0, [(0, 1), (1, 0)])] := rfl
  simp [cspVal, hc, hn]

-- The same machine handles a sparse large-index instance, a contradictory self-loop and a
-- truncated input. The witnesses are obtained through the public theorem alone.
example : ∃ S : Set (List Bool), S ∈ Cslib.Turing.MultiTapeTM.Classes.P ∧
    bitEncode sparse ∈ S ∧ bitEncode inconsistent ∉ S ∧ [] ∉ S := by
  obtain ⟨S, ht, _, hs, _, hgap, _⟩ := boolean_gap_two_csp_mem_promise_p
  have sep := (hgap (fun _ => 1) (fun _ => zero_lt_one)).1
  refine ⟨S, ht, sep.1 _ sparse_sat, sep.2 _ inconsistent_gap, ?_⟩
  rintro h
  obtain ⟨I, hI, _⟩ := (hs []).1 h
  cases hI

-- Empty constraints are satisfied even with no vertices; an out-of-range endpoint is malformed.
example : ((0, 2, []) : CSPInstance) ∈ satisfiable_instances ∧
    ¬boolean_instance (0, 2, [(0, 0, [(0, 0)])]) := by
  refine ⟨⟨by simp [boolean_instance, CSPWellFormed], Fin.elim0, ?_⟩, ?_⟩
  · simp [cspVal]
  · simp [boolean_instance, CSPWellFormed]

-- No decidability or upper bound on the threshold is needed by a client of the promise API.
example (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) : PromiseP satisfiable_instances (gap_no_instances τ) := by
  obtain ⟨_, _, _, _, _, gaps, _⟩ := boolean_gap_two_csp_mem_promise_p
  exact (gaps τ hτ).2

end CSLibExtTest.BooleanGapTwoCSP
