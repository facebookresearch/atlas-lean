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

Small networks exhibiting a fully reversible, a blocked and an irreversible-class reaction.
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

end WantedExt.Biology.ReversibilityClassesWanted
