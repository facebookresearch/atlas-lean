/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PegSolitaireDefs

namespace MetaMathlibExt.Complexity.NPComplete.PegSolitaire

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PegSolitaireInstance) :
    pegSolitaireDec (bitEncode i) = true ↔ WellFormed i ∧ PegSolitaireFeasible i := by
  simp [pegSolitaireDec, bitDecode_bitEncode]

/-- From the empty position no jump is possible, so it is the only reachable position. -/
private theorem reach_empty (n : ℕ) (Q : Finset (ℕ × ℕ))
    (h : Relation.ReflTransGen (Jump n) ∅ Q) : Q = ∅ := by
  induction h with
  | refl => rfl
  | tail _ hj ih =>
    subst ih
    obtain ⟨x, y, z, -, -, -, hx, -⟩ := hj
    simp at hx

/-- The decision problem accepts a `1 × 1` board with one peg: it is already solved. -/
example : pegSolitaireDec (bitEncode ([[true]] : PegSolitaireInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed size; decide, initial [[true]], .refl, by decide⟩

/-- It rejects a `1 × 1` board without a peg, a well-formed instance: nothing can jump. -/
example : WellFormed ([[false]] : PegSolitaireInstance) ∧
    pegSolitaireDec (bitEncode ([[false]] : PegSolitaireInstance)) = false := by
  have h : ¬ PegSolitaireFeasible ([[false]] : PegSolitaireInstance) := by
    rintro ⟨Q, hQ, hc⟩
    have he : initial ([[false]] : PegSolitaireInstance) = ∅ := by decide
    rw [he] at hQ
    rw [reach_empty _ _ hQ] at hc
    exact absurd hc (by decide)
  exact ⟨by unfold WellFormed size; decide, by
    simp [pegSolitaireDec, bitDecode_bitEncode, h]⟩

/-- It rejects a ragged board: its one peg already solves it, and only the squareness check
rejects it. -/
example : PegSolitaireFeasible ([[true], []] : PegSolitaireInstance) ∧
    pegSolitaireDec (bitEncode ([[true], []] : PegSolitaireInstance)) = false := by
  have hw : ¬ WellFormed ([[true], []] : PegSolitaireInstance) := by
    unfold WellFormed size; decide
  exact ⟨⟨_, .refl, by decide⟩, by simp [pegSolitaireDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : pegSolitaireDec [true] = false := by
  have h : bitDecode (α := PegSolitaireInstance) [true] = none := rfl
  simp [pegSolitaireDec, h]

end MetaMathlibExt.Complexity.NPComplete.PegSolitaire
