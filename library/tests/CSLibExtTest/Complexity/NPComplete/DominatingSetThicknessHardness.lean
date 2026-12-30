/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetThicknessHardness

/-!
Tests for the reduction from SAT to DOMINATING SET on graphs of thickness at most `k`: the public
theorem for several bounds `k`, an accepted one-vertex instance for every `k ≥ 1`, and rejected
inputs (an edge with no class to go to when `k = 0`, and an undecodable bitstring).
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetThickness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (dominatingSetThicknessDec 1) :=
  satDec_polyManyOneRed_dominatingSetThickness 1 le_rfl

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (dominatingSetThicknessDec 3) :=
  satDec_polyManyOneRed_dominatingSetThickness 3 (by norm_num)

/-- Every graph on one vertex is straight-line planar: it has no edges. -/
private theorem isPlanar_one (G : SimpleGraph (Fin 1)) : G.IsPlanar :=
  Or.inr ⟨fun _ => (0, 0), fun a b _ => Subsingleton.elim a b,
    fun _ _ h => (h.ne (Subsingleton.elim _ _)).elim,
    fun _ _ _ _ h => (h.ne (Subsingleton.elim _ _)).elim⟩

/-- A single vertex without edges, with the bound `K = 1`, is accepted for every `k ≥ 1`. -/
example (k : ℕ) (hk : 1 ≤ k) :
    dominatingSetThicknessDec k (bitEncode ((1, [], 1) : DominatingSetInstance)) = true := by
  simp only [dominatingSetThicknessDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨List.nodup_nil, by simp⟩, ⟨fun _ => ⟨0, hk⟩, fun _ => isPlanar_one _⟩, by decide,
    by decide⟩, ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩⟩

/-- With `k = 0` an edge has no class to go to, so every instance with an edge is rejected. -/
example : dominatingSetThicknessDec 0 (bitEncode ((2, [(0, 1)], 1) : DominatingSetInstance)) =
    false := by
  have hw : ¬ WellFormed 0 ((2, [(0, 1)], 1) : DominatingSetInstance) :=
    fun ⟨_, ⟨f, _⟩, _⟩ => (f ⟨0, by decide⟩).elim0
  simp [dominatingSetThicknessDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example (k : ℕ) : dominatingSetThicknessDec k [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetThicknessDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetThickness
