/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosLovaszCoverFamily.Weights

namespace MathlibExt.Combinatorics.ErdosLovaszCoverFamily

open Finset

-- At the lower endpoints, a uniform cost of two rules out a private deficit.
example : ∃ k : Mark, Sum.inl k.2 ∈ line k.1 ∧ ∀ v ∈ line k.1,
    (if v = Sum.inl k.2 then 4 else 2) < labels 10000 22500 k v := by
  obtain ⟨k, hk, h | ⟨j, hj, _, d, _, hd, _, h⟩⟩ :=
    budget_escape (P := 10000) (Q := 22500) le_rfl le_rfl (by decide)
      (fun _ ↦ 2) (by simp [Point, Aff, Dir, Fintype.card_sum, ZMod.card])
  · refine ⟨k, hk, fun v hv ↦ ?_⟩
    have := h v hv
    rw [show 2 * 2 = (4 : ℕ) by decide] at this
    omega
  · rw [sum_const, card_erase_of_mem hj, card_line, smul_eq_mul] at h
    omega

-- One unit left at every point of a fixed line rules out the bulk alternative.
example (l : Mark) (hl : Sum.inl l.2 ∈ line l.1) :
    let s := fun v ↦ if v ∈ line l.1 then weight 19999 44999 v else 0
    ∃ r : Line, ∃ j ∈ line r, s j < weight 20000 45000 j ∧ (∑ v ∈ (line r).erase j, s v) ≤ 24 := by
  intro s
  have hs : ∑ v, s v < 11 * 20000 + 45000 := by
    unfold s
    rw [sum_ite_mem_eq, sum_weight_line]
    decide
  obtain ⟨k, hk, h | ⟨j, hj, _, d, hd, hu, hj', h⟩⟩ :=
    budget_escape (P := 20000) (Q := 45000) (by decide) le_rfl (by decide) s hs
  · obtain ⟨v, hv, hv', _⟩ := common_crossing k l hk hl
    have he := h v hv
    cases v <;> simp [s, hv', labels, weight] at he
    split at he <;> omega
  · exact ⟨k.1, j, hj, by omega, by omega⟩

end MathlibExt.Combinatorics.ErdosLovaszCoverFamily
