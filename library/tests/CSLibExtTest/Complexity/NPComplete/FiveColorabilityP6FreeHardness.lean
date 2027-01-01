/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FiveColorabilityP6FreeHardness
import CSLibExt.Complexity.NPComplete.FiveColorabilityP6FreeFiveColorabilityP6FreeMemNP

/-!
# Tests for the reduction from SAT to 5-colorability of $P_6$-free graphs

The two halves of NP-completeness fit together, and the graph construction is checked on small edge
lists: no vertices, a triangle and the complete graph on four vertices. The last example shows that
six vertices cannot be replaced by five in the statement about induced paths.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FiveColorabilityP6Free

open BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp

example : NPComplete fiveColorabilityP6FreeDec :=
  NPComplete.mk fiveColorabilityP6Free_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_fiveColorabilityP6Free)

example : output 0 [] = (0, [], 5) := by decide

private theorem accepts_iff {L : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < L ∧ e.2 < L ∧ e.1 ≠ e.2) :
    fiveColorabilityP6FreeDec (bitEncode (output L es)) = true ↔ ∃ c, ColProper c es := by
  simp only [fiveColorabilityP6FreeDec, bitDecode_bitEncode, decide_eq_true_eq, wellFormed_output,
    true_and]
  exact colorable_output hb

example : fiveColorabilityP6FreeDec (bitEncode (output 3 [(0, 1), (1, 2), (2, 0)])) = true :=
  (accepts_iff (by decide)).mpr ⟨fun u => if u = 0 then 0 else if u = 1 then 1 else 2, by
    unfold ColProper; decide⟩

example : fiveColorabilityP6FreeDec (bitEncode
    (output 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts_iff (by decide)]
  rintro ⟨c, hc⟩
  have key : ∀ x y z w : Fin 3, ¬ (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) := by decide
  exact key (c 0) (c 1) (c 2) (c 3) (by simpa [ColProper] using hc)

-- Port, literal, hub of a third clause, literal, port.
example : (SimpleGraph.pathGraph 5).IsIndContained (GraphColoring.Graph (output 2 [])) := by
  let f (i : Fin 5) : Fin (10 * size 2) := ⟨![0, 7, 16, 37, 60] i, by revert i; decide⟩
  have inj : ∀ i j, (f i).val = (f j).val → i = j := by decide
  have adj : ∀ i j, Link (litVar 2 []) (isEdge 2 []) (f i) (f j) ∨
      Link (litVar 2 []) (isEdge 2 []) (f j) (f i) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    decide
  exact ⟨⟨f, fun i j h => inj i j (congrArg Fin.val h)⟩, fun {i j} =>
    (adj_iff _ _).trans ((adj i j).trans SimpleGraph.pathGraph_adj.symm)⟩

end MetaMathlibExt.Complexity.NPComplete.FiveColorabilityP6Free
