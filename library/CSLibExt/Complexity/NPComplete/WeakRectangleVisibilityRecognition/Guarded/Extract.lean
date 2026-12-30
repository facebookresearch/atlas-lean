/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Bands
public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Guarded.BarDrawing
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Bar drawings from layouts

For a finite graph with horizontal bands in a rectangle layout, order the bars by the
horizontal midpoints of the rectangles, breaking ties arbitrarily. The midpoint height of
any witnessing band gives a height at which its ends see each other. Choose one such
height symmetrically for each edge to obtain a bar drawing (`exists_barDrawing`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Internal

variable {V : Type*}

/-- Number a finite type in order of increasing `f`, breaking ties arbitrarily. -/
private theorem exists_numbering [Finite V] (f : V → ℝ) :
    ∃ k : V → ℕ, Function.Injective k ∧ ∀ x y, k x < k y → f x ≤ f y := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  refine ⟨fun x => (Tuple.sort (f ∘ e.symm)).symm (e x), ?_, fun x y h => ?_⟩
  · exact Fin.val_injective.comp ((Equiv.injective _).comp e.injective)
  · simpa using Tuple.monotone_sort (f ∘ e.symm) (Fin.lt_def.mpr h).le

/-- The abscissa of the middle of a rectangle. -/
private noncomputable def mid (r : Rect) : ℝ := (r.1 + r.2.1) / 2

/-- Height `t` is interior to both ends but to no other rectangle with midpoint between theirs. -/
private def SeesAt (R : V → Rect) (u v : V) (t : ℝ) : Prop :=
  ((R u).2.2.1 < t ∧ t < (R u).2.2.2) ∧ ((R v).2.2.1 < t ∧ t < (R v).2.2.2) ∧
    ∀ w, w ≠ u → w ≠ v → (mid (R u) ≤ mid (R w) ∧ mid (R w) ≤ mid (R v) ∨
      mid (R v) ≤ mid (R w) ∧ mid (R w) ≤ mid (R u)) → t ≤ (R w).2.2.1 ∨ (R w).2.2.2 ≤ t

/-- Seeing each other at a height is symmetric. -/
private theorem seesAt_comm (R : V → Rect) (u v : V) : SeesAt R u v = SeesAt R v u := by
  funext t
  refine propext ⟨fun h => ⟨h.2.1, h.1, fun w hu hv hw => h.2.2 w hv hu hw.symm⟩,
    fun h => ⟨h.2.1, h.1, fun w hu hv hw => h.2.2 w hv hu hw.symm⟩⟩

/-- The two ends of a horizontal band see each other at half the height of the band. -/
private theorem seesAt_of_hband {R : V → Rect} (hR : IsRectangleLayout R) {u v : V} {B : Rect}
    (hB : B.NonDegenerate) (h : HBand (R u) (R v) B)
    (hav : ∀ w, Disjoint B.region (R w).interiorRegion) :
    SeesAt R u v ((B.2.2.1 + B.2.2.2) / 2) := by
  obtain ⟨e₁, e₂, a₁, b₁, a₂, b₂⟩ := h
  have hB₁ := hB.1
  have hB₂ := hB.2
  have nu := (hR.1 u).1
  have nv := (hR.1 v).1
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun w hwu hwv hw => ?_⟩
  have nw := (hR.1 w).1
  unfold mid at hw
  have hw' : (R u).1 + (R u).2.1 ≤ (R w).1 + (R w).2.1 ∧
      (R w).1 + (R w).2.1 ≤ (R v).1 + (R v).2.1 := by
    rcases hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> constructor <;> linarith
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  have h₁ : (R u).2.1 < (R w).1 := by
    rcases (region_disjoint_region (hR.1 u) (hR.1 w)).mp (hR.2 u w hwu.symm) with h | h | h | h
    · exact h
    all_goals linarith
  have h₂ : (R w).2.1 < (R v).1 := by
    rcases (region_disjoint_region (hR.1 w) (hR.1 v)).mp (hR.2 w v hwv) with h | h | h | h
    · exact h
    all_goals linarith
  rcases (region_disjoint_interior hB (hR.1 w)).mp (hav w) with h | h | h | h <;> linarith

/-- Horizontal bands for all edges in one layout give a bar drawing of a finite graph. -/
theorem exists_barDrawing [Finite V] {R : V → Rect} (hR : IsRectangleLayout R)
    {G : SimpleGraph V} (hG : ∀ u v, G.Adj u v → ∃ B : Rect, B.NonDegenerate ∧
      (HBand (R u) (R v) B ∨ HBand (R v) (R u) B) ∧
      ∀ w, Disjoint B.region (R w).interiorRegion) : Nonempty (BarDrawing G) := by
  obtain ⟨x, hx, hmid⟩ := exists_numbering fun v => mid (R v)
  have spec {u v : V} (huv : G.Adj u v) : SeesAt R u v (Classical.epsilon (SeesAt R u v)) := by
    obtain ⟨B, hB, h, hav⟩ := hG u v huv
    refine Classical.epsilon_spec (p := SeesAt R u v) ⟨(B.2.2.1 + B.2.2.2) / 2, ?_⟩
    rcases h with h | h
    · exact seesAt_of_hband hR hB h hav
    · rw [seesAt_comm]
      exact seesAt_of_hband hR hB h hav
  refine ⟨⟨x, fun u v => Classical.epsilon (SeesAt R u v), hx,
    fun u v => by rw [seesAt_comm], fun u v w huv huw hwv => ?_⟩⟩
  have hwu : w ≠ u := fun e => by
    rw [e] at huw
    exact lt_irrefl _ huw
  have hwv' : w ≠ v := fun e => by
    rw [e] at hwv
    exact lt_irrefl _ hwv
  rcases (spec huv).2.2 w hwu hwv' (.inl ⟨hmid u w huw, hmid w v hwv⟩) with h | h
  · exact .inr fun z hz => h.trans_lt (spec hz).1.1
  · exact .inl fun z hz => (spec hz).1.2.trans_le h

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Internal
