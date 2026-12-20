/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.StrictSerializabilityMemNP

namespace MetaMathlibExt.Complexity.NPComplete.StrictSerializability

open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability (Schedule)

example : strictSerializabilityDec ∈ Cslib.Complexity.NP := strictSerializability_mem_NP

-- Moving the read past the write changes what it reads, but no write uses that read.
example : Matches [(1, 0)] [(0, 0, false), (1, 0, true)] [(1, 0, true), (0, 0, false)] := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨by decide, by decide, rfl, rfl, rfl, rfl, .nil⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact List.mem_singleton.mpr rfl
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact List.mem_singleton.mpr rfl

-- A read feeding a later write requires the link to its source, even when that source
-- is overwritten. Matching only the final write would miss this dependency.
private abbrev chain : Schedule := [(0, 0, true), (1, 0, false), (1, 0, true)]

example : ¬ Closed [(2, 2)] chain chain := by
  intro h
  have e := (h (2, 2) (by simp)).2.2.2.2.2.2
  change List.Forall₂ _ [1] [1] at e
  cases e with
  | cons h _ =>
    change (0, 0) ∈ ([(2, 2)] : Links) at h
    simp at h

-- A transaction with an empty variable list still participates in real-time order.
example : ¬ Ordered [(0, [], false), (1, [], true)] [1, 0] := by
  intro h
  have e := h 1 (by decide) 0 (by decide) (by unfold AllBefore; decide)
  exact absurd e (by decide)

end MetaMathlibExt.Complexity.NPComplete.StrictSerializability
