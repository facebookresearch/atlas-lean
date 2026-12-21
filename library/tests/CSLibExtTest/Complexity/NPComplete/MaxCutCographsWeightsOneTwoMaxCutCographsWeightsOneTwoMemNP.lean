/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwoMaxCutCographsWeightsOneTwoMemNP

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The membership statement, as proved. -/
example : maxCutCographsWeightsOneTwoDec ∈ Cslib.Complexity.NP :=
  maxCutCographsWeightsOneTwo_mem_NP

/-- A pattern with more vertices than the graph is not an induced subgraph of it. -/
private theorem not_indContained_of_card {a b : ℕ} (hab : b < a) (H : SimpleGraph (Fin a))
    (G : SimpleGraph (Fin b)) : ¬ H.IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- One edge of weight `2` between vertices `0` and `1`, with bound `K = 2`. -/
private abbrev yesInst : MaxCutCographsWeightsOneTwoInstance := (2, [(0, 1, 2)], 2)

/-- One edge of weight `1` between vertices `0` and `1`, with bound `K = 2`. -/
private abbrev noInst : MaxCutCographsWeightsOneTwoInstance := (2, [(0, 1, 1)], 2)

private theorem yes_dec : maxCutCographsWeightsOneTwoDec (bitEncode yesInst) = true := by
  have hw : WellFormed yesInst :=
    ⟨by unfold MaxCut.WellFormed; decide, by decide, not_indContained_of_card (by decide) _ _,
      by decide⟩
  have hf : MaxCutCographsWeightsOneTwoFeasible yesInst :=
    ⟨{0}, by decide, [(0, 1, 2)], by decide, by decide, by decide⟩
  simp [maxCutCographsWeightsOneTwoDec, bitDecode_bitEncode, hw, hf]

private theorem no_dec : maxCutCographsWeightsOneTwoDec (bitEncode noInst) = false := by
  have hf : ¬ MaxCutCographsWeightsOneTwoFeasible noInst := by
    rintro ⟨S, -, cut, hsub, hK, -⟩
    rcases List.sublist_singleton.mp hsub with rfl | rfl <;> simp at hK
  simp [maxCutCographsWeightsOneTwoDec, bitDecode_bitEncode, hf]

/-- The polynomial-time verifier given by membership in NP accepts a short certificate for the
yes-instance whose single edge of weight `2` is cut by `{0}`. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode yesInst).length ∧
        R (bitEncode yesInst, w) = true := by
  obtain ⟨p, R, hR, hspec⟩ := maxCutCographsWeightsOneTwo_mem_NP
  exact ⟨p, R, hR, (hspec _).1 yes_dec⟩

/-- The same verifier rejects every short certificate for the no-instance whose single edge has
weight `1 < K = 2`. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode noInst).length →
        R (bitEncode noInst, w) = false := by
  obtain ⟨p, R, hR, hspec⟩ := maxCutCographsWeightsOneTwo_mem_NP
  refine ⟨p, R, hR, fun w hw => ?_⟩
  rw [Bool.eq_false_iff]
  intro hRw
  have := (hspec _).2 ⟨w, hw, hRw⟩
  rw [no_dec] at this
  exact Bool.false_ne_true this

/-- Bit strings that decode to no instance are rejected by every short certificate. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∀ w : List Bool, w.length ≤ p.eval 1 → R ([true], w) = false := by
  obtain ⟨p, R, hR, hspec⟩ := maxCutCographsWeightsOneTwo_mem_NP
  refine ⟨p, R, hR, fun w hw => ?_⟩
  have h : bitDecode (α := MaxCutCographsWeightsOneTwoInstance) [true] = none := rfl
  rw [Bool.eq_false_iff]
  intro hRw
  have := (hspec [true]).2 ⟨w, hw, hRw⟩
  simp [maxCutCographsWeightsOneTwoDec, h] at this

end MetaMathlibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwo
