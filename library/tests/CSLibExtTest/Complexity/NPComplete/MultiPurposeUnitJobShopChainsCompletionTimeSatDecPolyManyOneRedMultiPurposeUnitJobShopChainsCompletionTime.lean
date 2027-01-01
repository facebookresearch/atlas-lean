/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTimeSatDecPolyManyOneRedMultiPurposeUnitJobShopChainsCompletionTime
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.Fintype.Sigma

/-! # Decision preservation for concrete CNF inputs -/

namespace CSLibExtTest.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTime

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTime

private def satisfiableFormula : CNF := [[(0, true), (1, false)], [(1, true)]]

private def contradictoryFormula : CNF := [[(0, true)], [(0, false)]]

-- One polynomial-time map sends a two-clause satisfiable formula and a contradiction
-- to instances with different scheduling decisions.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    multiPurposeUnitJobShopChainsCompletionTimeDec (f (encodeCNF satisfiableFormula)) = true ∧
    multiPurposeUnitJobShopChainsCompletionTimeDec (f (encodeCNF contradictoryFormula)) =
      false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_multiPurposeUnitJobShopChainsCompletionTime
  refine ⟨f, hp, ?_, ?_⟩
  · rw [← hf, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [satisfiableFormula, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [← hf, Bool.eq_false_iff, ne_eq, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨a, ha⟩
    have forced (b : Bool) : a 0 = b := by
      have hc : [(0, b)] ∈ contradictoryFormula := by cases b <;> simp [contradictoryFormula]
      obtain ⟨x, v, h, hx⟩ := ha [(0, b)] hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact hx
    exact Bool.noConfusion ((forced true).symm.trans (forced false))

/-- The clock and rows can be emitted as a single canonically encoded pair. -/
example : Cslib.Complexity.PolynomialEncoding.PolyRaw (fun x => (satClock x, satRows x)) :=
  .pair (.of_bits satClock_poly) (.of_bits satRows_poly)

/-- Even for a truncated input the rows fill exactly the clock's number of positions, but
there is no placement. -/
example :
    Fintype.card ((j : Fin (satRows [true]).length) × Fin ((satRows [true]).get j).length) =
      (satClock [true]).length ∧ ¬ Placement (satRows [true]) (satClock [true]) := by
  rw [row_card, (satWords_size [true]).2.2, ← satDec_iff_placement,
    Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (x := [true]) rfl]
  simp

/-- An empty conjunction admits a placement with a balanced clock and balanced rows. -/
example :
    let x := encodeCNF []
    Placement (satRows x) (satClock x) ∧ (satClock x).count true = (satClock x).count false ∧
      ∀ r ∈ satRows x, r.count true = r.count false := by
  refine ⟨(satDec_iff_placement _).mp ?_, satWords_balanced _⟩
  rw [Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
  exact ⟨fun _ => false, by simp⟩

end CSLibExtTest.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTime
