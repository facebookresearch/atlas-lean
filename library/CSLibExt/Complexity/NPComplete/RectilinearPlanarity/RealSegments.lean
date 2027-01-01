/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Chart
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarityDefs
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import Mathlib.Analysis.Convex.Segment

/-!
# Real axis segments and coordinate boxes

On a horizontal or vertical edge the closed real segment is the
unordered interval in the product order. A rectilinear drawing thus
restricts to a chart on any list of graph edges.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

/-- For two points sharing at least one coordinate the graph segment
is their product-order interval, by
`FlipDistancePointSetTriangulation.Internal.Geometry.segment_eq_segment`
and `segment_eq_uIcc` on the varying axis. -/
theorem axis_segment {x y : ℝ × ℝ} (h : x.1 = y.1 ∨ x.2 = y.2) :
    SimpleGraph.Segment x y = Set.uIcc x y := by
  rw [FlipDistancePointSetTriangulation.Internal.Geometry.segment_eq_segment,
    Set.uIcc_prod_eq]
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change a = c ∨ b = d at h
  rcases h with rfl | rfl
  · rw [← Prod.image_mk_segment_right, segment_eq_uIcc]
    ext ⟨u,v⟩
    simp [eq_comm, and_comm]
  · rw [← Prod.image_mk_segment_left, segment_eq_uIcc]
    ext ⟨u,v⟩
    simp [eq_comm]

variable {A V : Type*} {G : SimpleGraph V} {f : V → ℝ × ℝ}

/-- A rectilinear drawing restricts along a label assignment which
carries the given edges to graph edges and is injective on their endpoints. -/
theorem IsRectilinearDrawing.chart (h : IsRectilinearDrawing G f)
    {E : A → A → Prop} {g : A → V} (hg : ∀ ⦃a b⦄, E a b → G.Adj (g a) (g b))
    (hi : ∀ ⦃a b c d⦄, E a b → E c d → ∀ v w, (v = a ∨ v = b) →
      (w = c ∨ w = d) → g v = g w → v = w) : Chart E (f ∘ g) := by
  refine ⟨fun _ _ he => ⟨h.1.ne (hg he).ne, h.2.1 (hg he)⟩, ?_⟩
  intro a b c d he hf hn z hz
  have hac := hi he hf a c (.inl rfl) (.inl rfl)
  have had := hi he hf a d (.inl rfl) (.inr rfl)
  have hbc := hi he hf b c (.inr rfl) (.inl rfl)
  have hbd := hi he hf b d (.inr rfl) (.inr rfl)
  have hne : ({g a, g b} : Set V) ≠ {g c, g d} := by
    rw [ne_eq, Set.pair_eq_pair_iff]
    rw [ne_eq, Sym2.eq_iff] at hn
    grind
  simp only [Function.comp_apply, ← axis_segment (h.2.1 (hg he)),
    ← axis_segment (h.2.1 (hg hf))] at hz
  obtain ⟨h₁, h₂⟩ := h.2.2.1 (hg he) (hg hf) hne hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
  rcases h₁ with rfl | rfl
  · exact ⟨a, .inl rfl, Or.imp (fun t => hac (h.1 t)) (fun t => had (h.1 t)) h₂, rfl⟩
  · exact ⟨b, .inr rfl, Or.imp (fun t => hbc (h.1 t)) (fun t => hbd (h.1 t)) h₂, rfl⟩

/-- An injective chart of the adjacency relation gives a rectilinear
drawing if non-isolated vertices are the only vertices on its edges. -/
theorem Chart.drawing (h : Chart G.Adj f) (hi : Function.Injective f)
    (ha : ∀ ⦃a b⦄, G.Adj a b → ∀ v, f v ∈ Set.uIcc (f a) (f b) → ∃ w, G.Adj v w) :
    IsRectilinearDrawing G f := by
  refine ⟨hi, fun _ _ he => (h.axis he).2, ?_, ?_⟩
  · intro a b c d he hf hn z hz
    rw [ne_eq, Set.pair_eq_pair_iff] at hn
    rw [axis_segment (h.axis he).2, axis_segment (h.axis hf).2] at hz
    obtain ⟨v, h₁, h₂, rfl⟩ := h.meet he hf (by rwa [ne_eq, Sym2.eq_iff]) z hz
    exact ⟨by rcases h₁ with rfl | rfl <;> simp, by rcases h₂ with rfl | rfl <;> simp⟩
  · intro a b v he hv
    rw [axis_segment (h.axis he).2] at hv
    obtain ⟨w, hw⟩ := ha he v hv
    exact h.on_edge he hw (.inl rfl) hv

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
