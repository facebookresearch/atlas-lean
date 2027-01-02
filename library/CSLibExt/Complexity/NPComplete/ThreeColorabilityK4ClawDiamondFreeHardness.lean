/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeHardness.Glue
import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeHardness.Emit

/-!
# SAT reduces to 3-colorability without four-cliques, claws, or diamonds

After the reduction to unrestricted 3-colorability, use one Boolean signal per
vertex and color. Pairs of vertices carry these signals. The graph constrains at
least one signal at each vertex to be true, and no two endpoints of an edge to
share a true signal. The construction and its proof are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree

open BitstringEncoding Cslib.Complexity.Karp Circuit

private theorem correct {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      threeColorabilityK4ClawDiamondFreeDec (convertGraph (encodeE n es)) := by
  let e : Input := fun j => es.getD j (0, 0)
  have get (j) (hj : j < es.length) : e j = es[j] := by simp [e, List.getD, hj]
  have he : Bounded n es.length e := by
    intro j hj
    rw [get j hj]
    have h := hb _ (List.getElem_mem hj)
    exact ⟨h.1, h.2.1⟩
  have hw := wellFormed he
  have ht : ∀ p ∈ (graph n es.length e).2.1,
      p.1 < (graph n es.length e).1 ∧ p.2 < (graph n es.length e).1 ∧ p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨h, g, l, _⟩ := hw.1.2 p hp
    exact ⟨h, g, l⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, convert_encodeE]
  simp only [threeColorabilityK4ClawDiamondFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  change _ ↔ WellFormed (graph n es.length e) ∧
    (edgeGraph (graph n es.length e).1 (graph n es.length e).2.1).Colorable 3
  have hs : ∀ p ∈ es, p.1 < n ∧ p.2 < n := fun p hp => ⟨(hb p hp).1, (hb p hp).2.1⟩
  rw [and_iff_right hw, and_iff_right hs, colorable_iff_exists_colProper ht,
    colorable_iff_exists_colProper hb, proper_iff he, satisfies_iff he]
  apply exists_congr
  intro f
  constructor
  · intro h j hj
    rw [get j hj]
    exact h _ (List.getElem_mem hj)
  · intro h p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    simpa only [get j hj] using h j hj

/-- **SAT reduces to 3-COLORABILITY OF (K4, CLAW, DIAMOND)-FREE GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Král', Kratochvíl, Tuza
and Woeginger (2001). -/
public theorem satDec_polyManyOneRed_threeColorabilityK4ClawDiamondFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorabilityK4ClawDiamondFreeDec := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvert, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx]
  exact correct hb

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree
