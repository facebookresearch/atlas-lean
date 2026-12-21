/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiCutMemNP

/-!
# MULTI-CUT membership tests

A single free edge suffices to separate two opposite demands. A repeated edge is malformed,
even if one of its weights has a noncanonical encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiCutMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultiCut

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∀ n : ℕ, 1 < n → ∃ w : List Bool,
      let x := bitEncode ((n, [(0, 1, 0)], [(0, 1), (1, 0)], 1) : MultiCutInstance)
      w.length ≤ p.eval x.length ∧ R (x, w) = true := by
  obtain ⟨p, R, hR, h⟩ := multiCut_mem_NP
  refine ⟨p, R, hR, fun n hn => (h _).mp ?_⟩
  simp only [multiCutDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, hn, show 0 < n by omega], [(0, 1, 0)], .refl _, by simp, ?_⟩
  intro q hq hs ht hr
  obtain ⟨walk⟩ := hr
  have hne : q.1 ≠ q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide
  generalize hu : (⟨q.1, hs⟩ : Fin n) = u at walk
  cases walk with
  | nil => exact hne (congrArg Fin.val hu)
  | cons ha _ => exact (SimpleGraph.deleteEdges_adj.mp ha).2 (SimpleGraph.deleteEdges_adj.mp ha).1

-- The weight payloads `false` and `false,true` both decode to two.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    let e := delimit [] ++ delimit [true] ++ [false]
    let x := delimit [false, true] ++ (delimit (delimit e ++ delimit (e ++ [true])) ++
      (delimit [] ++ [true]))
    ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := multiCut_mem_NP
  refine ⟨p, R, hR, ?_⟩
  intro e x w hw
  have hd : bitDecode (α := MultiCutInstance) x = some (2, [(0, 1, 2), (0, 1, 2)], [], 1) := by
    dsimp only [x, e]
    decide
  have hno : multiCutDec x ≠ true := by simp [multiCutDec, hd, WellFormed]
  exact Bool.eq_false_iff.mpr fun hr => hno ((h x).mpr ⟨w, hw, hr⟩)

end CSLibExtTest.Complexity.NPComplete.MultiCutMemNP
