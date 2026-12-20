/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletionMemNP

/-!
# PARTIAL LATIN SQUARE: ANOTHER COMPLETION NP membership tests

The tests extract the verifier that NP membership provides. It accepts some certificate within the
polynomial length bound for the yes-instance with the empty `2 × 2` partial square and the given
completion `[[1, 2], [2, 1]]`, which has the other completion `[[2, 1], [1, 2]]`, and no
certificate within that bound for the no-instance whose partial square is already full, so that its
only completion is the given one.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartialLatinSquareAnotherCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartialLatinSquareAnotherCompletion

-- The empty `2 × 2` partial square, completed to `[[1, 2], [2, 1]]`.
private def emptySquare : PartialLatinSquareAnotherCompletionInstance :=
  ((2, [[0, 0], [0, 0]]), [[1, 2], [2, 1]])

-- A full `2 × 2` matrix is a completion of the empty square when it is a Latin square.
private theorem isCompletion_empty (C : List (List ℕ)) (hl : C.length = 2)
    (hr : ∀ row ∈ C, row.length = 2) (hb : ∀ row ∈ C, ∀ x ∈ row, x ≤ 2)
    (h0 : ∀ r < 2, ∀ c < 2, (C.getD r []).getD c 0 ≠ 0)
    (hrow : ∀ r < 2, (C.getD r []).Perm ((List.range 2).map (· + 1)))
    (hcol : ∀ c < 2, ((List.range 2).map fun r => (C.getD r []).getD c 0).Perm
      ((List.range 2).map (· + 1))) :
    IsCompletion emptySquare.1 C := by
  have hM : ∀ r < 2, ∀ c < 2, ([[0, 0], [0, 0]].getD r []).getD c 0 = 0 := by decide
  rw [isCompletion_iff]
  simp only [entry_eq_getD]
  exact ⟨⟨Nat.two_pos, hl, hr, hb⟩, h0, fun r hr' c hc => Or.inl (hM r hr' c hc), C, hl, hr,
    fun _ _ _ _ => Or.inr rfl, hrow, hcol⟩

private theorem emptySquare_accepted :
    partialLatinSquareAnotherCompletionDec (bitEncode emptySquare) = true := by
  have hw : WellFormed emptySquare :=
    (wellFormed_iff _).mpr ⟨⟨by decide, rfl, by decide, by decide⟩, isCompletion_empty _ rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have hf : PartialLatinSquareAnotherCompletionFeasible emptySquare :=
    (partialLatinSquareAnotherCompletionFeasible_iff _).mpr ⟨[[2, 1], [1, 2]],
      isCompletion_empty _ rfl (by decide) (by decide) (by decide) (by decide) (by decide),
      by decide⟩
  exact (partialLatinSquareAnotherCompletionDec_eq_true_iff _).mpr
    ⟨_, bitDecode_bitEncode _, hw, hf⟩

-- The partial square is already the full Latin square `[[1, 2], [2, 1]]`.
private def fullSquare : PartialLatinSquareAnotherCompletionInstance :=
  ((2, [[1, 2], [2, 1]]), [[1, 2], [2, 1]])

private theorem fullSquare_rejected :
    partialLatinSquareAnotherCompletionDec (bitEncode fullSquare) = false := by
  have hf : ¬ PartialLatinSquareAnotherCompletionFeasible fullSquare := by
    intro h
    obtain ⟨C, hC, hne⟩ := (partialLatinSquareAnotherCompletionFeasible_iff _).mp h
    obtain ⟨⟨-, hl, hr, -⟩, -, hag, -⟩ := (isCompletion_iff _ _).mp hC
    obtain ⟨r₀, r₁, rfl⟩ := List.length_eq_two.mp hl
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hr r₀ (by simp))
    obtain ⟨c, d, rfl⟩ := List.length_eq_two.mp (hr r₁ (by simp))
    have ha := hag 0 (by decide) 0 (by decide)
    have hb := hag 0 (by decide) 1 (by decide)
    have hc := hag 1 (by decide) 0 (by decide)
    have hd := hag 1 (by decide) 1 (by decide)
    simp only [fullSquare, entry_eq_getD] at ha hb hc hd hne
    simp at ha hb hc hd
    subst ha hb hc hd
    exact hne rfl
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨i, hi, -, hfi⟩ := (partialLatinSquareAnotherCompletionDec_eq_true_iff _).mp h
  rw [bitDecode_bitEncode, Option.some.injEq] at hi
  subst hi
  exact hf hfi

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode emptySquare).length ∧
      R (bitEncode emptySquare, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode fullSquare).length →
      R (bitEncode fullSquare, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := partialLatinSquareAnotherCompletion_mem_NP
  refine ⟨p, R, hR, (h _).mp emptySquare_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode fullSquare, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [fullSquare_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.PartialLatinSquareAnotherCompletionMemNP
