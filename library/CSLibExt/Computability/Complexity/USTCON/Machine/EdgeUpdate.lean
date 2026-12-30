/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.PortCompare
import Mathlib.Tactic

/-! # Correctness of transposing an edge's endpoints

For an in-range edge-list index whose endpoints have been scanned, the update implements exactly
the slot transition of the input walk. An endpoint label outside the vertex range leaves the
slot unchanged, rather than rejecting the input.
-/

public section

namespace Cslib.Complexity.USTCON.Machine.Blocks

open Cslib.Complexity.BitstringSpan

private inductive Tree where
  | stay
  | take (side : Bool)
  | test (bound side : Bool) (yes no : Tree)

private def cmpBlock (bound side : Bool) : Block :=
  let a := if side then 24 else 22
  let b := if side then 25 else 23
  let k := if side then 4 else 8
  if bound then compareSpans a b 9 10 (bump k) (bump 2)
  else compareSpans 17 18 a b advanceCurrent (bump k)

private def testBit (x : List Bool) (v : Slot) (j : ℕ) (bound side : Bool) : Bool :=
  if bound then fieldLt x (endpointSpan x j side) (vertexCountSpan x)
  else fieldEq x (slotSpan x v) (endpointSpan x j side)

private def Tree.block : Tree → Block
  | .stay => nop
  | .take side => series [copy (if side then 24 else 22) 17, copy (if side then 25 else 23) 18,
      copy (if side then 2 else 1) 19]
  | .test b e yes no => .seq (cmpBlock b e)
      (.branch (eqR 35 (if b then 1 else 0)) yes.block no.block)

private def Tree.slot (x : List Bool) (v : Slot) (j : ℕ) : Tree → Slot
  | .stay => v
  | .take side => .endpoint j side
  | .test b e yes no => if testBit x v j b e then yes.slot x v j else no.slot x v j

private theorem tree_correct {x : List Bool} (r : ℕ → Bool) {F : ℕ} (hf : x.length + 3 ≤ F)
    {j : ℕ} {v : Slot} (tree : Tree) {s : Frame 48 x} (h : EdgeContext s v j) :
    Returns r F s tree.block (fun u =>
      Preserves s u crossScratch ∧ Current u (tree.slot x v j)) := by
  induction tree generalizing s with
  | stay => exact ⟨s, eval_nop .., ⟨rfl, rfl, fun _ _ => rfl⟩, h.current⟩
  | take side => exact select_endpoint r F h side
  | test b e yes no iy ino =>
    have cmp : ∃ t, (cmpBlock b e).eval r F s = some (.ok t) ∧ Preserves s t cmpScratch ∧
        decide (t.reg 35 = t.reg (if b then 1 else 0)) = testBit x v j b e := by
      cases b
      · exact endpoint_match r h e hf
      · exact endpoint_bound r h e hf
    apply compare_dispatch r F s _ _ _ _ (testBit x v j b e) _ cmp
    intro u keep
    have carry (w : Frame 48 x) (kw : Preserves u w crossScratch) : Preserves s w crossScratch :=
      (keep.trans kw).mono (by unfold crossScratch; simp)
    cases result : testBit x v j b e with
    | false =>
      obtain ⟨w, ev, kw, cur⟩ := ino (h.after_cmp keep)
      exact ⟨w, ev, carry w kw, by simpa [Tree.slot, result] using cur⟩
    | true =>
      obtain ⟨w, ev, kw, cur⟩ := iy (h.after_cmp keep)
      exact ⟨w, ev, carry w kw, by simpa [Tree.slot, result] using cur⟩

private def crossing : Tree := .test true false
  (.test true true (.test false false (.take true) (.test false true (.take false) .stay)) .stay)
  .stay

/-- **The selected edge block implements the slot transposition.** If the port names a listed
edge, with its endpoints already scanned, the machine returns the exact slot chosen by the
input walk. Out-of-range endpoint labels cause a stay rather than rejection of the instance. -/
theorem eval_crossEdge {x : List Bool} (r : ℕ → Bool) {F : ℕ} {s : Frame 48 x} {j : ℕ} {v : Slot}
    (hf : x.length + 3 ≤ F) (hj : j < edgeCount x) (h : EdgeContext s v j) :
    Returns r F s crossEdge (fun u => Preserves s u crossScratch ∧ Current u (nextSlot x v j)) := by
  have eq : crossing.slot x v j = nextSlot x v j := by
    unfold crossing nextSlot
    simp only [Tree.slot, testBit, hj, true_and, slotSpan, ite_true, Bool.false_eq_true, ite_false]
    split_ifs <;> simp_all
  rw [← eq]
  exact tree_correct r hf crossing h

end Cslib.Complexity.USTCON.Machine.Blocks
