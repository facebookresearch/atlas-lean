/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumStringAttractorMemNP
import Mathlib.Data.List.TakeDrop

/-!
# Lower bounds on string attractors

An attractor of a nonempty string has at least one position and at least as many positions as
there are distinct letters, by considering one-letter substrings.
-/

public section

namespace WantedExt.ComputerScience.StringAttractors

open MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor

/-- **Lower bounds on string attractors.** Every string attractor `Γ` of a nonempty string `T`
(`IsStringAttractor`, Kempa and Prezza, Definition 3.1, with natural-number letters and zero-based
positions) has at least one position and at least as many positions as `T` has distinct letters.

Source: D. Kempa and N. Prezza, *At the Roots of Dictionary Compression: String Attractors*,
STOC 2018, pp. 827–840, doi:10.1145/3188745.3188814, Definition 3.1 and Examples 3.2–3.3;
arXiv:1710.10964v4. -/
theorem card_le_card_of_isStringAttractor (T : List ℕ) (_hT : 1 ≤ T.length)
    (Γ : Finset ℕ) (_hΓ : IsStringAttractor T Γ) :
    1 ≤ Γ.card ∧ T.toFinset.card ≤ Γ.card := by
  have hpos : 1 ≤ T.toFinset.card :=
    Finset.one_le_card.mpr ((List.toFinset_nonempty_iff T).mpr (List.length_pos_iff.mp _hT))
  suffices h : T.toFinset.card ≤ Γ.card from ⟨hpos.trans h, h⟩
  let letter (x : Γ) : T.toFinset :=
    ⟨T.get ⟨x, _hΓ.1 x x.property⟩, List.mem_toFinset.mpr (List.get_mem ..)⟩
  apply Finset.card_le_card_of_surjective (f := letter)
  rintro ⟨a, ha⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
  obtain ⟨j, k, hjk, hk, heq, x, hx, hjx, hxk⟩ := _hΓ.2 i i le_rfl hi
  -- The matching occurrence has length one, so its only position is the mark.
  have hlen := congrArg List.length heq
  simp only [substring, List.length_take, List.length_drop] at hlen
  have hj : j = x := by omega
  have hkx : k = x := by omega
  subst j k
  refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
  rw [substring, substring, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
    List.take_one_drop_eq_of_lt_length hk, List.take_one_drop_eq_of_lt_length hi] at heq
  exact (List.cons.inj heq).1

end WantedExt.ComputerScience.StringAttractors
