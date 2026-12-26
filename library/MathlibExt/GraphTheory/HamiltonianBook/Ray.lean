/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Probes near a vertex

In a finite straight-line planar drawing with distinct vertex abscissae, choose an
interior point on each oriented edge before the next vertex abscissa in the direction
of travel. At two edges leaving the same vertex we compare the contributions to the
vertical ray count in both directions.
-/

namespace MetaMathlibExt.FiveColor.HamiltonianBook

variable {V : Type*} {G : SimpleGraph V} (D : Drawing G)

/-- An abscissa strictly between those of distinct vertices `a` and `b`, with all vertices
strictly to the left or right of `a` still on that side of the chosen abscissa. -/
@[expose] public def Near (a b : V) (t : ℝ) : Prop :=
  ((D.x a < t ∧ t < D.x b) ∨ (D.x b < t ∧ t < D.x a)) ∧
    (∀ v, D.x a < D.x v → t < D.x v) ∧ ∀ v, D.x v < D.x a → D.x v < t

/-- In a drawing with distinct abscissae on a finite vertex type, we can choose a
near abscissa for each ordered pair of distinct vertices simultaneously. -/
public theorem near_points [Finite V] : ∃ τ : V → V → ℝ, ∀ a b, a ≠ b → Near D a b (τ a b) := by
  classical
  let _ := Fintype.ofFinite V
  suffices ∀ a b, ∃ t, a ≠ b → Near D a b t from Classical.skolem.mp
    (fun a => Classical.skolem.mp (this a))
  intro a b
  by_cases h : a = b
  · exact ⟨0, fun h' => (h' h).elim⟩
  rcases lt_or_gt_of_ne (D.xinj.ne h) with hab | hba
  · let s := Finset.univ.filter (fun v => D.x a < D.x v)
    obtain ⟨u, hu, hm⟩ := Finset.exists_min_image s D.x
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
    obtain ⟨t, ht, ht'⟩ := exists_between (Finset.mem_filter.mp hu).2
    have hr (v) (hv : D.x a < D.x v) := ht'.trans_le
      (hm v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
    exact ⟨t, fun _ => ⟨.inl ⟨ht, hr b hab⟩, hr, fun _ hv => hv.trans ht⟩⟩
  · let s := Finset.univ.filter (fun v => D.x v < D.x a)
    obtain ⟨u, hu, hm⟩ := Finset.exists_max_image s D.x
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩⟩
    obtain ⟨t, ht, ht'⟩ := exists_between (Finset.mem_filter.mp hu).2
    have hl (v) (hv : D.x v < D.x a) := (hm v
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)).trans_lt ht
    exact ⟨t, fun _ => ⟨.inr ⟨hl b hba, ht'⟩, fun _ hv => ht'.trans hv, hl⟩⟩

variable {D} {a b c : V} {t u : ℝ}

/-- A near abscissa lies in the closed horizontal span of the two vertices. -/
public theorem Near.span (h : Near D a b t) : Span D a b t := by
  rcases h.1 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨(min_le_left ..).trans h₁.le, h₂.le.trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans h₁.le, h₂.le.trans (le_max_left ..)⟩

private theorem no_tie (hab : G.Adj a b) (hac : G.Adj a c) (hne : b ≠ c)
    (ht : Near D a b t) (hc : Span D a c t) : D.slope a b ≠ D.slope a c := by
  intro e
  have hpair : ({a, b} : Set V) ≠ {a, c} := by
    intro eq
    have h : b ∈ ({a, c} : Set V) := eq ▸ Set.mem_insert_of_mem _ rfl
    simp [hab.ne.symm, hne] at h
  obtain ⟨w, hw, _, he⟩ := shared_of_equal D hab hac hpair ht.span hc (by simp [Drawing.height, e])
  rcases hw with rfl | rfl <;> rcases ht.1 with h | h <;> linarith

private theorem both_right (hab : G.Adj a b) (hac : G.Adj a c) (hne : b ≠ c)
    (ht : Near D a b t) (hu : Near D a c u) (hb : D.x a < D.x b) (hc : D.x a < D.x c) :
    rayEdge D a c t (D.height a b t) + rayEdge D a b u (D.height a c u) = 1 := by
  have h₁ : D.x a < t := by rcases ht.1 with h | h <;> linarith
  have h₂ : D.x a < u := by rcases hu.1 with h | h <;> linarith
  have hs := D.slope_ne hab hac hb hc hne
  simp only [rayEdge, Drawing.height_lt_iff_slope D h₁, Drawing.height_lt_iff_slope D h₂]
  rcases lt_or_gt_of_ne hs with h | h <;>
    simp [tick, h, h.not_gt, h₁.le, h₂.le, (ht.2.1 c hc).not_ge, (hu.2.1 b hb).not_ge]

private theorem both_left (hab : G.Adj a b) (hac : G.Adj a c) (hne : b ≠ c)
    (ht : Near D a b t) (hu : Near D a c u) (hb : D.x b < D.x a) (hc : D.x c < D.x a) :
    rayEdge D a c t (D.height a b t) + rayEdge D a b u (D.height a c u) = -1 := by
  have h₁ : t < D.x a := by rcases ht.1 with h | h <;> linarith
  have h₂ : u < D.x a := by rcases hu.1 with h | h <;> linarith
  have hs := no_tie hab hac hne ht ⟨(min_le_right ..).trans (ht.2.2 c hc).le,
    h₁.le.trans (le_max_left ..)⟩
  have hcmp (v w : V) (x : ℝ) (hx : x < D.x a) :
      D.height a v x < D.height a w x ↔ D.slope a w < D.slope a v := by
    simp only [Drawing.height, add_lt_add_iff_left, mul_lt_mul_left_of_neg (sub_neg.mpr hx)]
  simp only [rayEdge, hcmp b c t h₁, hcmp c b u h₂]
  rcases lt_or_gt_of_ne hs with h | h <;>
    simp [tick, h, h.not_gt, h₁.not_ge, h₂.not_ge, (ht.2.2 c hc).le, (hu.2.2 b hb).le]

/-- In a straight-line planar drawing with distinct abscissae, let `b` and `c` be distinct
neighbors of `a`. Evaluate each outgoing edge's signed vertical ray count near `a` on the
other edge. The sum is one if both neighbors lie to the right, minus one if both lie to
the left, and zero otherwise. -/
public theorem paired_rays (hab : G.Adj a b) (hac : G.Adj a c) (hne : b ≠ c)
    (ht : Near D a b t) (hu : Near D a c u) :
    rayEdge D a c t (D.height a b t) + rayEdge D a b u (D.height a c u) =
      tick (D.x a < D.x b ∧ D.x a < D.x c) - tick (D.x b < D.x a ∧ D.x c < D.x a) := by
  rcases lt_or_gt_of_ne (D.xinj.ne hab.ne) with hb | hb <;>
    rcases lt_or_gt_of_ne (D.xinj.ne hac.ne) with hc | hc
  · simpa [tick, hb, hc, hb.not_gt] using both_right hab hac hne ht hu hb hc
  · have h₁ : D.x a < t := by rcases ht.1 with h | h <;> linarith
    have h₂ : u < D.x a := by rcases hu.1 with h | h <;> linarith
    simp [rayEdge, tick, h₁.le, h₂.not_ge, (hc.trans h₁).le, (h₂.trans hb).not_ge,
      hc.not_gt, hb.not_gt]
  · have h₁ : t < D.x a := by rcases ht.1 with h | h <;> linarith
    have h₂ : D.x a < u := by rcases hu.1 with h | h <;> linarith
    simp [rayEdge, tick, h₂.le, h₁.not_ge, (hb.trans h₂).le, (h₁.trans hc).not_ge,
      hc.not_gt, hb.not_gt]
  · simpa [tick, hb, hc, hb.not_gt] using both_left hab hac hne ht hu hb hc

end MetaMathlibExt.FiveColor.HamiltonianBook
