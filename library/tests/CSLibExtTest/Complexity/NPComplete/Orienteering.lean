/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Orienteering
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Algorithms.SAT.DPLL.Correctness

/-!
# Tests for orienteering

A three-vertex route collects a positive score by taking a detour. The NP-completeness
theorem also supplies a single polynomial-time reduction that sends satisfiable and
unsatisfiable CNF formulas to opposite decisions.
-/

namespace CSLibExtTest.Complexity.NPComplete.Orienteering

open MetaMathlibExt.Complexity.NPComplete.Orienteering
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.CookLevin Cslib.Logic.LegacyPL Cslib.Algorithms.SAT.DPLL

private abbrev detour : OrienteeringInstance :=
  (3, [[0, 2, 1], [2, 0, 2], [1, 2, 0]], 0, 2, [0, 5, 0], 4, 5)

private theorem detour_accepts : orienteeringDec (bitEncode detour) = true := by
  simp only [orienteeringDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hsym : ∀ u v : Fin 3, travelTime detour u v = travelTime detour v u := by decide
  refine ⟨⟨rfl, ?_, fun u hu v hv => hsym ⟨u, hu⟩ ⟨v, hv⟩,
    by decide, by decide, by decide, rfl, rfl, rfl⟩, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rfl
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  exact ⟨0, 2, .cons h01 h12.toWalk, rfl, rfl, by simp, Nat.le_refl 4, Nat.le_refl 5⟩

example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    IsPolyTime R ∧ ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode detour).length ∧ R (bitEncode detour, w) := by
  obtain ⟨p, R, hR, h⟩ := orienteering_npComplete.1
  exact ⟨p, R, hR, (h _).mp detour_accepts⟩

private abbrev positive : CNF := [[(0, true)]]
private abbrev conflicting : CNF := [[(0, true)], [(0, false)]]

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    orienteeringDec (f (encodeCNF positive)) = true ∧
    orienteeringDec (f (encodeCNF conflicting)) = false := by
  obtain ⟨f, hf, h⟩ := orienteering_npComplete.2 satDec
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    exact dpll_eq_true_iff.mp (by rfl)
  · rw [← h, Bool.eq_false_iff, ne_eq, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    intro hc
    have hd := dpll_eq_true_iff.mpr hc
    change false = true at hd
    contradiction

end CSLibExtTest.Complexity.NPComplete.Orienteering
