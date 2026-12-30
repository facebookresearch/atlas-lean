/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.List.Rotate

/-! # Conjugacy of mutually embedded circular words -/

public section

namespace MetaMathlibExt

/-- For words `x` and `y` over a finite alphabet, suppose each word contains a rotation of the
other as a not necessarily contiguous subsequence. Then there are words `u` and `v` with
`x = u ++ v` and `y = v ++ u`. All four words may be empty. The finite alphabet restriction
matches the statement for channel words; the implication does not require it.

Source: [P. A. Abdulla and B. Jonsson, *Undecidable verification problems for programs with
unreliable channels* (revised report, §4.1, p. 9, Lemma 4.1)][abdullaJonssonUnreliableChannels]
(not read; unverified). -/
theorem conjugate_of_mutual_rotate_sublist {α : Type*} [_fin : Finite α] {x y : List α}
    (hxy : ∃ i : ℕ, (x.rotate i).Sublist y) (hyx : ∃ j : ℕ, (y.rotate j).Sublist x) :
    ∃ u v : List α, x = u ++ v ∧ y = v ++ u := by
  obtain ⟨i, hi⟩ := hxy
  obtain ⟨j, hj⟩ := hyx
  have h : x.rotate i = y :=
    hi.eq_of_length_le (by simpa only [List.length_rotate] using hj.length_le)
  exact ⟨x.take (i % x.length), x.drop (i % x.length), (List.take_append_drop _ _).symm,
    h.symm.trans List.rotate_eq_drop_append_take_mod⟩

end MetaMathlibExt
