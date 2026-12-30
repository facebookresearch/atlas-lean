/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Fan

/-!
# Internal crossing tests for the two rows

An ordinary chord within one row cannot cross a bridge. Two bridges cross precisely
when their indices run in opposite orders. All tests are for the original numbered
points and apply without a triangulation hypothesis.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Model

open Internal.Geometry
open Cslib.Algorithms.Lean.Geometry (Straddles)

variable {n : ℕ} {I : Instance} {t : Coeff n} (M : Model t I) (e : Slot n)

/-- A chain vertex in the ambient numbering of the model. -/
abbrev atStep (r : Bool) (i : Step n) := M.idx (rowPt e r i)

/-- In clean coordinates the other row lies on the inner side of an increasing row chord. -/
theorem across (ht : Clean t) (r : Bool) {i j : Step n} (h : i < j) (k : Step n) :
    Lens.Side r (Orient (pts I) (M.atStep e r i) (M.atStep e r j) (M.atStep e (!r) k)) := by
  let L := M.lens e
  apply (M.ordered ht e).across r (L.atRow r i) (L.atRow r j) (L.atRow (!r) k)
    (L.label _ _) (L.label _ _) (L.label _ _)
  · rw [L.index, L.index]; exact Int.ofNat_lt.mpr h
  · left; rw [Lens.RealRank,L.index]; omega

/-- In clean coordinates a row point strictly between the indices of a chord of its row
lies on the inner side of that chord. -/
theorem between (ht : Clean t) (r : Bool) {i j k : Step n} (h : i < k) (h' : k < j) :
    Lens.Side r (Orient (pts I) (M.atStep e r i) (M.atStep e r j) (M.atStep e r k)) := by
  let L := M.lens e
  apply (M.ordered ht e).between r (L.atRow r i) (L.atRow r j) (L.atRow r k)
    (L.label _ _) (L.label _ _) (L.label _ _)
  · rw [L.index, L.index]; exact Int.ofNat_lt.mpr h
  · rw [L.index, L.index]; exact Int.ofNat_lt.mpr h'

/-- In clean coordinates an upper-to-lower bridge separates the strict row prefixes
from the strict suffixes. -/
theorem bridge_sign (ht : Clean t) (i j : Step n) (r : Bool) (k : Step n) :
    let z := Orient (pts I) (M.atStep e true i) (M.atStep e false j) (M.atStep e r k)
    (z < 0 ↔ k < if r then i else j) ∧ (0 < z ↔ (if r then i else j) < k) := by
  let z := Orient (pts I) (M.atStep e true i) (M.atStep e false j) (M.atStep e r k)
  let u := if r then i else j
  have left (h : k < u) : z < 0 := by
    unfold z
    cases r
    · rw [← orient_cyclic, orient_swap_ab]
      exact neg_neg_iff_pos.mpr (M.across e ht false (j := j) h i)
    · rw [orient_cyclic]
      exact M.across e ht true (j := i) h j
  have right (h : u < k) : 0 < z := by
    unfold z
    cases r
    · rw [← orient_cyclic]
      exact M.across e ht false (i := j) h i
    · rw [orient_swap_bc]
      exact neg_pos.mpr (M.across e ht true (i := i) h j)
  change (z < 0 ↔ k < u) ∧ (0 < z ↔ u < k)
  rcases lt_trichotomy k u with h | h | h
  · exact ⟨iff_of_true (left h) h, iff_of_false (left h).not_gt h.not_gt⟩
  · have hz : z = 0 := by
      unfold z; rw [h]; unfold u
      cases r
      · exact orient_self_mid _ _ _
      · exact orient_self_right _ _ _
    rw [hz, h]; simp only [lt_self_iff_false, and_self]
  · exact ⟨iff_of_false (right h).not_gt h.not_gt, iff_of_true (right h) h⟩

/-- In clean coordinates two bridges cross exactly when their endpoint orders are
strictly opposite. -/
theorem bridge_cross (ht : Clean t) (i j k l : Step n) :
    Crosses (pts I) (M.atStep e true i) (M.atStep e false j) (M.atStep e true k)
      (M.atStep e false l) ↔ (i < k ∧ l < j) ∨ (k < i ∧ j < l) := by
  simp only [Crosses, Straddles, (M.bridge_sign e ht _ _ _ _).1,
    (M.bridge_sign e ht _ _ _ _).2, Bool.false_eq_true, ↓reduceIte]
  tauto

/-- In clean coordinates an increasing same-row chord never crosses a bridge. -/
theorem chord_bridge (ht : Clean t) (r : Bool) {i j : Step n} (h : i < j) (k l : Step n) :
    ¬ Crosses (pts I) (M.atStep e r i) (M.atStep e r j)
      (M.atStep e true k) (M.atStep e false l) := by
  rintro ⟨hs,hc⟩
  have sign (a : Step n) := M.bridge_sign e ht k l r a
  rw [Straddles,(sign i).2,(sign j).1,(sign i).1,(sign j).2] at hs
  obtain ⟨hi,hj⟩ := hs.resolve_left fun h' => h'.1.not_ge (h.trans h'.2).le
  have mid := M.between e ht r hi hj
  cases r
  · have ha : 0 < Orient (pts I) (M.atStep e false i) (M.atStep e false j) (M.atStep e true k) :=
      M.across e ht false h k
    exact hc.elim (fun h => (not_lt_of_ge (le_of_lt mid)) h.2) (fun h => ha.not_ge h.1.le)
  · have ha : Orient (pts I) (M.atStep e true i) (M.atStep e true j) (M.atStep e false l) < 0 :=
      M.across e ht true h l
    exact hc.elim (fun h => (not_lt_of_ge (le_of_lt mid)) h.1) (fun h => ha.not_ge h.2.le)

/-- In clean coordinates an increasing chord of one row cannot cross a chord of the other. -/
theorem apart (ht : Clean t) (r : Bool) {i j : Step n} (h : i < j) (k l : Step n) :
    ¬ Crosses (pts I) (M.atStep e r i) (M.atStep e r j)
      (M.atStep e (!r) k) (M.atStep e (!r) l) := by
  have h₁ := M.across e ht r h k
  have h₂ := M.across e ht r h l
  rintro ⟨_,hs⟩
  cases r <;> simp only [Lens.Side, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ <;>
    rcases hs with h | h <;> linarith

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Model
