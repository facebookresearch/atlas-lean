/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Separating segments in a straight-line drawing

Including degenerate segments in the disjointness test keeps every vertex off the edges
not incident to it, even for isolated vertices. Two edges with one endpoint in common
cannot overlap either: one of the other endpoints would lie on the opposite edge.
-/

open Set Filter Topology SimpleGraph

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour

variable {V : Type} {R : V → V → Prop} {p : V → ℂ} {a b c d : V}

/-- Either orientation of a link of `R`, or a single vertex. -/
@[expose] public def Stroke (R : V → V → Prop) (a b : V) : Prop :=
  a = b ∨ R a b ∨ R b a

/-- Closed segments with no common vertex are disjoint, including single-vertex segments. -/
@[expose] public def Clear (R : V → V → Prop) (p : V → ℂ) : Prop :=
  ∀ ⦃a b c d⦄, Stroke R a b → Stroke R c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    Disjoint (segment ℝ (p a) (p b)) (segment ℝ (p c) (p d))

/-- A stroke can be read in reverse. -/
public theorem Stroke.symm (h : Stroke R a b) : Stroke R b a := by
  unfold Stroke at *
  tauto

/-- Disjoint singleton strokes give an injective vertex placement. -/
public theorem Clear.inj (h : Clear R p) : Function.Injective p := by
  intro a b he
  by_contra hn
  have hd := h (a := a) (c := b) (.inl rfl) (.inl rfl) hn hn hn hn
  simp [he] at hd

/-- A segment in a clear drawing contains no vertex except its endpoints. -/
public theorem Clear.vertex (h : Clear R p) (hab : Stroke R a b)
    (hc : p c ∈ segment ℝ (p a) (p b)) : c = a ∨ c = b := by
  by_contra! hn
  exact Set.disjoint_left.mp (h (.inl rfl) hab hn.1 hn.2 hn.1 hn.2)
    (left_mem_segment ℝ _ _) hc

private theorem nested {u v z : ℂ} {s t : ℝ} (hs : 0 < s) (ht : s ≤ t)
    (he : s • (v - u) = t • (z - u)) : z ∈ segment ℝ u v := by
  have ht' := hs.trans_le ht
  rw [segment_eq_image']
  refine ⟨s / t, ⟨div_nonneg hs.le ht'.le, (div_le_one ht').mpr ht⟩, ?_⟩
  change u + (s / t) • (v - u) = z
  rw [div_eq_inv_mul, mul_smul, he, inv_smul_smul₀ ht'.ne', add_sub_cancel]

/-- Segments to distinct neighbors in a clear drawing meet only at their common source. -/
public theorem Clear.common (h : Clear R p) (hab : Stroke R a b) (hac : Stroke R a c)
    (hbc : b ≠ c) {x : ℂ} (hx : x ∈ segment ℝ (p a) (p b))
    (hy : x ∈ segment ℝ (p a) (p c)) : x = p a := by
  by_contra hn
  have hba : b ≠ a := by rintro rfl; simp_all only [segment_same, mem_singleton_iff]
  have hca : c ≠ a := by rintro rfl; simp_all only [segment_same, mem_singleton_iff]
  rw [segment_eq_image'] at hx hy
  obtain ⟨s, ⟨hs, _⟩, he⟩ := hx
  obtain ⟨t, ⟨ht, _⟩, hf⟩ := hy
  have heq := add_left_cancel (he.trans hf.symm)
  rcases hs.eq_or_lt with h0 | hs
  · exact hn (by simpa [← h0] using he.symm)
  rcases ht.eq_or_lt with h0 | ht
  · exact hn (by simpa [← h0] using hf.symm)
  rcases le_total s t with hst | hts
  · exact hbc ((h.vertex hab (nested hs hst heq)).resolve_left hca).symm
  · exact hbc ((h.vertex hac (nested ht hts heq.symm)).resolve_left hba)

private theorem from_plane {x y z : ℂ}
    (h : Complex.equivRealProd z ∈ Segment (Complex.equivRealProd x) (Complex.equivRealProd y)) :
    z ∈ segment ℝ x y := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  simp only [Complex.equivRealProd_apply] at hx hy
  rw [segment_eq_image']
  refine ⟨t, ⟨ht, ht'⟩, Complex.ext ?_ ?_⟩
  · simpa only [Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul] using hx.symm
  · simpa only [Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul] using hy.symm

/-- If the edges of a graph are strokes of a clear drawing, the graph is planar. -/
public theorem Clear.planar (h : Clear R p) {G : SimpleGraph V}
    (he : ∀ ⦃a b⦄, G.Adj a b → Stroke R a b) : G.IsPlanar := by
  refine Or.inr ⟨Complex.equivRealProd ∘ p, Complex.equivRealProd.injective.comp h.inj,
    fun _ _ e => (Complex.equivRealProd.injective.comp h.inj).ne e.ne, ?_⟩
  intro a b c d hab hcd hd z hz
  obtain ⟨x, rfl⟩ := Complex.equivRealProd.surjective z
  have hx := from_plane (x := p a) (y := p b) hz.1
  have hy := from_plane (x := p c) (y := p d) hz.2
  have ha := he hab
  have hc := he hcd
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Function.comp_apply,
    Equiv.apply_eq_iff_eq]
  by_cases h₁ : a = c
  · subst c
    have := h.common ha hc (fun h' => hd (by rw [h'])) hx hy
    simp [this]
  by_cases h₂ : a = d
  · subst d
    rw [segment_symm] at hy
    have := h.common ha hc.symm (fun h' => hd (by rw [h', Set.pair_comm])) hx hy
    simp [this]
  rw [segment_symm] at hx
  by_cases h₃ : b = c
  · subst c
    have := h.common ha.symm hc h₂ hx hy
    simp [this]
  by_cases h₄ : b = d
  · subst d
    rw [segment_symm] at hy
    have := h.common ha.symm hc.symm h₁ hx hy
    simp [this]
  exact (Set.disjoint_left.mp (h ha.symm hc h₃ h₄ h₁ h₂) hx hy).elim

/-- Disjointness of two closed segments persists for sufficiently small positive changes
of a parameter if all four endpoints are continuous and they are disjoint at zero. -/
public theorem small_disjoint {a b c d : ℝ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d)
    (h : Disjoint (segment ℝ (a 0) (b 0)) (segment ℝ (c 0) (d 0))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Disjoint (segment ℝ (a t) (b t)) (segment ℝ (c t) (d t)) := by
  let I := Icc (0 : ℝ) 1
  let bad : Set (ℝ × I × I) := {x | a x.1 + x.2.1.val • (b x.1 - a x.1) =
    c x.1 + x.2.2.val • (d x.1 - c x.1)}
  have closed : IsClosed (Prod.fst '' bad) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_eq (by fun_prop) (by fun_prop))
  have good : (0 : ℝ) ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨t, u, v⟩, he, ht⟩
    change t = 0 at ht
    subst t
    rw [segment_eq_image', segment_eq_image'] at h
    exact Set.disjoint_left.mp h ⟨u, u.property, he⟩ ⟨v, v.property, rfl⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closed.isOpen_compl.mem_nhds good)] with t ht
  rw [segment_eq_image', segment_eq_image']
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  exact ht ⟨(t, ⟨u, hu⟩, ⟨v, hv⟩), he.symm, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour
