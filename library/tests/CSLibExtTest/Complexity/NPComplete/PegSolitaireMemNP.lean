/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PegSolitaireMemNP

/-!
# PEG SOLITAIRE (GENERALIZED HI-Q) NP membership tests

The tests decide a `3 × 3` board that one jump down a column solves and a `2 × 2` board whose two
pegs, on a diagonal, cannot jump. They extract the verifier that NP membership provides: it
accepts a short certificate for the first board and rejects every short certificate for the
second.
-/

namespace CSLibExtTest.Complexity.NPComplete.PegSolitaireMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PegSolitaire

-- Pegs on `(0, 2)` and `(1, 2)`: the jump down the last column leaves one peg, on `(2, 2)`.
private def column : PegSolitaireInstance :=
  [[false, false, true], [false, false, true], [false, false, false]]

-- Pegs on `(0, 0)` and `(1, 1)`, which share no row and no column.
private def diagonal : PegSolitaireInstance := [[true, false], [false, true]]

private theorem column_accepted : pegSolitaireDec (bitEncode column) = true := by
  classical
  simp only [pegSolitaireDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed size; decide, {(2, 2)}, ?_, by decide⟩
  refine Relation.ReflTransGen.single
    ⟨(0, 2), (1, 2), (2, 2), Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, by decide, by decide, ?_, ?_,
      ?_, ?_⟩ <;> decide

private theorem diagonal_no_jump (Q : Finset (ℕ × ℕ)) : ¬ Jump 2 (initial diagonal) Q := by
  rintro ⟨x, y, z, hline, -, -, hx, hy, -, -⟩
  have hP : initial diagonal = {(0, 0), (1, 1)} := by decide
  rw [hP] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [InLine] at hline

private theorem diagonal_reach {Q : Finset (ℕ × ℕ)}
    (hQ : Relation.ReflTransGen (Jump (size diagonal)) (initial diagonal) Q) :
    Q = initial diagonal := by
  induction hQ with
  | refl => rfl
  | tail _ hj ih => exact absurd (ih ▸ hj) (diagonal_no_jump _)

private theorem diagonal_rejected : pegSolitaireDec (bitEncode diagonal) = false := by
  have hf : ¬ PegSolitaireFeasible diagonal := fun ⟨Q, hQ, hc⟩ => by
    rw [diagonal_reach hQ] at hc
    exact absurd hc (by decide)
  simp [pegSolitaireDec, hf]

/-- The verifier that NP membership provides accepts a certificate within the bound for the column
board and none for the diagonal board. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode column).length ∧
      R (bitEncode column, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode diagonal).length →
      R (bitEncode diagonal, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := pegSolitaire_mem_NP
  have hno : ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode diagonal).length ∧
      R (bitEncode diagonal, w) = true := by
    rw [← h, diagonal_rejected]
    exact Bool.false_ne_true
  refine ⟨p, R, hR, (h (bitEncode column)).1 column_accepted, fun w hw => ?_⟩
  exact Bool.eq_false_iff.2 fun hr => hno ⟨w, hw, hr⟩

end CSLibExtTest.Complexity.NPComplete.PegSolitaireMemNP
