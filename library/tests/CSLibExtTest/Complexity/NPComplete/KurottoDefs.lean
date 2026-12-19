/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KurottoDefs

namespace MetaMathlibExt.Complexity.NPComplete.Kurotto

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : KurottoInstance) :
    kurottoDec (bitEncode i) = true ↔ WellFormed i ∧ KurottoFeasible i := by
  simp [kurottoDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := KurottoInstance

/-- A single circle numbered `n`. -/
private abbrev circle (n : ℕ) : Inst := [[(true, true, n)]]

/-- A board with one row and one column has the single cell `(0, 0)`. -/
private theorem one_cell {i : Inst} (h₁ : rows i = 1) (h₂ : cols i = 1) (p : Cell i) :
    p = (⟨0, by omega⟩, ⟨0, by omega⟩) :=
  Prod.ext (Fin.ext (by have := p.1.2; omega)) (Fin.ext (by have := p.2.2; omega))

/-- With no black cell nothing extends from any cell. -/
private theorem extending_empty (i : Inst) (p : Cell i) : extending i ∅ p = ∅ := by
  ext q
  simp [extending]

/-- The circle numbered `0` is solved by leaving every cell white: accepted. -/
example : kurottoDec (bitEncode (circle 0)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, ⟨∅, by simp,
    fun p _ _ => by rw [extending_empty, one_cell rfl rfl p, Set.ncard_empty]; rfl⟩⟩

/-- The only cell is a circle, so no cell is black, and nothing extends from it: the circle
numbered `1` is unsolvable. -/
private theorem circle_one_infeasible : ¬ KurottoFeasible (circle 1) := by
  rintro ⟨B, hB, hn⟩
  have hB' : B = ∅ := Set.eq_empty_of_forall_notMem fun p hp => by
    have := hB p hp
    rw [one_cell rfl rfl p] at this
    exact absurd this (by decide)
  subst hB'
  have := hn (⟨0, by decide⟩, ⟨0, by decide⟩) rfl rfl
  rw [extending_empty] at this
  simp [entry] at this

/-- The decision problem rejects the well-formed circle numbered `1`. -/
example : WellFormed (circle 1) ∧ kurottoDec (bitEncode (circle 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  cases h : kurottoDec (bitEncode (circle 1))
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 circle_one_infeasible

/-- A number on a cell without a circle is malformed, although the rules ignore it. -/
example : KurottoFeasible [[(false, true, 1)]] ∧ ¬ WellFormed ([[(false, true, 1)]] : Inst) :=
  ⟨⟨∅, by simp, fun p h _ => by rw [one_cell rfl rfl p] at h; exact absurd h (by decide)⟩,
    by unfold WellFormed; decide⟩

/-- A cell without a number must store `0`. -/
example : ¬ WellFormed ([[(true, false, 3)]] : Inst) := by unfold WellFormed; decide

/-- A ragged board is malformed. -/
example : ¬ WellFormed ([[(false, false, 0), (false, false, 0)], [(false, false, 0)]] : Inst) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : kurottoDec [true] = false := by
  have h : bitDecode (α := KurottoInstance) [true] = none := rfl
  simp [kurottoDec, h]

end MetaMathlibExt.Complexity.NPComplete.Kurotto
