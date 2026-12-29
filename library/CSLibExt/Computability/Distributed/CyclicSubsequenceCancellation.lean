/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.DeBruijnExtension

/-!
# Subsequence cancellation up to a cyclic shift

If `x ++ z` can be obtained by deleting letters from `z ++ y`, some rotation of `x`
can be obtained by deleting letters from `y`.
-/

public section

namespace Cslib.Distributed.LossyChannelSystems

open WantedExt.Biology.DeBruijnExtensionWanted (CircularSubsequence)

private theorem exists_append_swap_sublist {α : Type*} (x y z : List α)
    (h : (x ++ z).Sublist (z ++ y)) : ∃ u v, x = u ++ v ∧ (v ++ u).Sublist y := by
  obtain ⟨l, r, he, hl, hr⟩ := List.sublist_append_iff.mp h
  rcases List.append_eq_append_iff.mp he with ⟨p, rfl, hz⟩ | ⟨v, hx, rfl⟩
  · cases r with
    | nil =>
      have hlen := hl.length_le
      rw [hz, List.append_nil, List.length_append] at hlen
      have hx : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst x
      exact ⟨[], [], rfl, by simp⟩
    | cons a r =>
      obtain ⟨u, v, hx, huv⟩ := exists_append_swap_sublist x (a :: r) p (hz ▸ hl)
      exact ⟨u, v, hx, huv.trans hr⟩
  · exact ⟨l, v, hx, ((List.Sublist.refl v).append hl).trans hr⟩
termination_by z.length
decreasing_by simp [hz]

/-- Let `x`, `y`, and `z` be words over a finite alphabet, allowing empty words. If `x ++ z` is a
subsequence of `z ++ y`, there are words `u` and `v` such that `x = u ++ v` and `v ++ u` is a
subsequence of `y`. In particular, `x` is a circular subsequence of `y`. The alphabet's finiteness
is part of the statement but is not needed for the proof.

Source: [P. A. Abdulla and B. Jonsson, *Undecidable verification problems for programs with
unreliable channels* (archived revised research report, §4.1, pp. 9–10,
Lemma 4.2)][abdulla-jonsson-unreliable-channels] (not read; unverified). -/
theorem circularSubsequence_of_append_sublist {α : Type*} [_finite : Finite α]
    {x y z : List α} (h : (x ++ z).Sublist (z ++ y)) :
    CircularSubsequence x y ∧ ∃ u v, x = u ++ v ∧ (v ++ u).Sublist y := by
  obtain ⟨u, v, hx, huv⟩ := exists_append_swap_sublist x y z h
  refine ⟨⟨u.length, 0, ?_⟩, u, v, hx, huv⟩
  simpa only [hx, List.rotate_append_length_eq, List.rotate_zero] using huv

end Cslib.Distributed.LossyChannelSystems
