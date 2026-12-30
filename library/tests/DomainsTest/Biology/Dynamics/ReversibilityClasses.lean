/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.ReversibilityClasses

/-!
# Reversibility classes regression checks

Small networks exhibiting a fully reversible, a blocked and an irreversible-class reaction, and one
network with a reaction in each of the four classes.
-/

@[expose] public section

namespace WantedExt.Biology.ReversibilityClassesWanted

open WantedExt.Biology.FluxCouplingWanted

-- With no metabolites constrained (`S = 0`) and no irreversible reactions, the single reaction
-- carries flux `1`, so it is fully reversible.
private theorem fully_reversible_example :
    (0 : Fin 1) ∈ (reversibilityClasses 1 1 0 ∅).frev := by
  rw [(reversibilityClasses 1 1 0 ∅).mem_frev_iff]
  refine ⟨by simp [reversibleReactions], fun _ => 1, ⟨by simp, by simp⟩, by norm_num, by simp⟩

-- With `S = (1)` every steady-state flux vanishes, so the single reaction is blocked.
private theorem blocked_example :
    (0 : Fin 1) ∈ (reversibilityClasses 1 1 !![1] ∅).blk := by
  rw [(reversibilityClasses 1 1 !![1] ∅).mem_blk_iff]
  intro v hv
  have h := congrFun hv.1 0
  simpa [Matrix.mulVec, dotProduct] using h

-- With `S = (1 -1)` and reaction `1` irreversible, the steady states are `v 0 = v 1 ≥ 0`.
-- Reaction `1` is irreversible, so it is neither fully reversible nor pseudo-irreversible, and
-- the flux `(1, 1)` is nonzero on it: it lies in `irev`.
private theorem irreversible_example :
    (1 : Fin 2) ∈ (reversibilityClasses 1 2 !![1, -1] {1}).irev := by
  rw [(reversibilityClasses 1 2 !![1, -1] {1}).mem_irev_iff]
  refine ⟨?_, fun _ => 1, ⟨?_, by simp⟩, by norm_num⟩
  · rintro (h | h)
    · rw [(reversibilityClasses 1 2 !![1, -1] {1}).mem_frev_iff] at h
      exact h.1 (by simp)
    · rw [(reversibilityClasses 1 2 !![1, -1] {1}).mem_prev_iff] at h
      exact h.1.1 (by simp)
  · ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- Five reactions with `v 0 = v 1 - v 2` and `v 4 = 0` at steady state, of which `1` and `2` are
-- irreversible. Each class of the partition has a reaction: the flux of `0` takes both signs but
-- vanishes with the irreversible fluxes, `1` is irreversible and carries flux, `3` is unconstrained
-- and `4` is blocked.
private theorem four_classes_example :
    let R := reversibilityClasses 2 5 !![1, -1, 1, 0, 0; 0, 0, 0, 0, 1] {1, 2}
    0 ∈ R.prev ∧ 1 ∈ R.irev ∧ 3 ∈ R.frev ∧ 4 ∈ R.blk := by
  intro R
  have hC (v : Fin 5 → ℝ) : v ∈ fluxCone !![1, -1, 1, 0, 0; 0, 0, 0, 0, 1] {1, 2} ↔
      v 0 - v 1 + v 2 = 0 ∧ v 4 = 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2 := by
    simp [fluxCone, funext_iff, Fin.forall_fin_two, dotProduct, Fin.sum_univ_five,
      ← sub_eq_add_neg, and_assoc]
  simp only [R.mem_prev_iff, R.mem_irev_iff, R.mem_frev_iff, R.mem_blk_iff, Set.mem_union,
    IsPseudoIrreversible, IsFullyReversible, IsBlocked, reversibleReactions, hC]
  refine ⟨⟨⟨by simp, ?_⟩, ![1, 1, 0, 0, 0], by simp, ![-1, 0, 1, 0, 0], by simp⟩,
    ⟨by simp, ![1, 1, 0, 0, 0], by simp⟩, ⟨by simp, ![0, 0, 0, 1, 0], by simp⟩, fun v hv => hv.2.1⟩
  rintro ⟨-, v, hv, h0, h⟩
  grind [h 1 (by simp), h 2 (by simp)]

-- The classes are pairwise disjoint, so reaction `0` is in none of the other three.
private theorem partition_example :
    let R := reversibilityClasses 2 5 !![1, -1, 1, 0, 0; 0, 0, 0, 0, 1] {1, 2}
    0 ∉ R.frev ∧ 0 ∉ R.irev ∧ 0 ∉ R.blk := by
  have h := (reversibilityClasses_partition (m := 2) !![1, -1, 1, 0, 0; 0, 0, 0, 0, 1] {1, 2}).1
  simp only [List.pairwise_cons, Set.disjoint_left] at h
  grind [four_classes_example]

end WantedExt.Biology.ReversibilityClassesWanted
