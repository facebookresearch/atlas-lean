/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedBMemNP

/-!
# Two isolated vertices at the smallest stated bound

Two singleton parts work; one part would satisfy the size bound but fail connectivity.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedB

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedB
open MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForest (Graph)

private abbrev isolated (K : ℕ) : FixedBoundInstance := (2, [], [1, 1], K)

private theorem two : boundedComponentSpanningForestUnitWeightsDec 3 (bitEncode (isolated 2)) =
    true := by
  simp only [boundedComponentSpanningForestUnitWeightsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, 2, le_rfl, id, Function.surjective_id, fun j => ⟨?_, ?_⟩⟩
  · unfold WellFormed MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForest.WellFormed
    decide
  · rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨⟨j, rfl⟩⟩⟩
    have he : u = v := Subtype.ext (u.property.trans v.property.symm)
    rw [he]
  · revert j
    decide

private theorem one : boundedComponentSpanningForestUnitWeightsDec 3 (bitEncode (isolated 1)) =
    false := by
  simp only [boundedComponentSpanningForestUnitWeightsDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, k, hk, c, -, hc⟩
  have h : c 0 = c 1 := Fin.ext (by change k ≤ 1 at hk; omega)
  have empty : Graph (withBound (isolated 1) 3) = ⊥ := by
    ext
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, isolated]
  have hr := (hc (c 1)).1.preconnected ⟨0, h⟩ ⟨1, rfl⟩
  rw [empty] at hr
  have he := SimpleGraph.reachable_bot.mp hr
  exact zero_ne_one (congrArg Subtype.val he)

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    ∀ K ∈ [1, 2], (∃ w : List Bool, w.length ≤ p.eval (bitEncode (isolated K)).length ∧
      V (bitEncode (isolated K), w) = true) ↔ K = 2 := by
  obtain ⟨p, V, ht, hv⟩ := boundedComponentSpanningForestUnitWeightsFixedB_mem_NP 3 le_rfl
  refine ⟨p, V, ht, fun K hK => ?_⟩
  rw [← hv]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl <;> simp [one, two]

end CSLibExtTest.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedB
