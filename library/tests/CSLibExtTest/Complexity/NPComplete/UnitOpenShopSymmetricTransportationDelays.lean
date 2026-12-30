/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays

/-!
# Tests for the reduction to unit open shop with symmetric transportation delays
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays

open Cslib.CookLevin
open Cslib.Logic.LegacyPL (CNFSat)

private theorem sat_on_encoding (φ : CNF) :
    satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  have h (p : Prop) [Decidable p] : (if p then true else false) = true ↔ p := by
    by_cases hp : p <;> simp [hp]
  rw [satDec, h]
  change (∃ ψ, encodeCNF ψ = encodeCNF φ ∧ CNFSat ψ) ↔ CNFSat φ
  exact ⟨fun ⟨ψ, h, hs⟩ => encodeCNF_injective h ▸ hs, fun hs => ⟨φ, rfl, hs⟩⟩

example : ∃ reduce : List Bool → List Bool, ComplexityTheory.IsPolyTime reduce ∧
    unitOpenShopSymmetricTransportationDelaysDec
      (reduce (encodeCNF [[(0, true), (1, false)], [(0, false), (1, true)]])) = true ∧
    unitOpenShopSymmetricTransportationDelaysDec
      (reduce (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    unitOpenShopSymmetricTransportationDelaysDec (reduce []) = false := by
  obtain ⟨reduce, hp, h⟩ := satDec_polyManyOneRed_unitOpenShopSymmetricTransportationDelays
  refine ⟨reduce, hp, ?_, ?_, ?_⟩
  · rw [← h, sat_on_encoding]
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← h, ← Bool.not_eq_true, sat_on_encoding]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hx, hb⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hy, hc⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ := hy
    rw [hb] at hc
    contradiction
  · rw [← h]
    classical
    have hn : [] ∉ SATLang := by
      rintro ⟨φ, hφ, _⟩
      cases φ <;> simp [encodeCNF, List.replicate_succ] at hφ
    simp [satDec, hn]

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays
