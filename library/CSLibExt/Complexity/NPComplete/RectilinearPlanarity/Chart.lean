/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Data.Sym.Sym2

/-!
# Comparing closed coordinate boxes

Use an ordered pair for each edge but distinguish edges by their
unordered endpoints. Only labels used by edges are constrained.
For distinct unordered edges with intersecting boxes, compatibility
holds exactly when the lower and upper corners of the intersection
coincide and the edges share an endpoint label.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

variable {A X : Type*} [LinearOrder X] {a b c d : A}

/-- Different points on one horizontal or vertical line. -/
def Axis (x y : X × X) := x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)

/-- Any site in the intersection of two coordinate boxes must be the
site of a shared endpoint, unless the two unordered edges coincide. -/
def Compatible (p : A → X × X) (a b c d : A) : Prop :=
  s(a, b) ≠ s(c, d) → ∀ z ∈ Set.uIcc (p a) (p b) ∩ Set.uIcc (p c) (p d),
    ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ z = p v

/-- A placement of a relation by nondegenerate axis segments which
meet only at common endpoints for distinct unordered edges. -/
structure Chart (E : A → A → Prop) (p : A → X × X) : Prop where
  /-- Each listed segment has distinct endpoints sharing a coordinate. -/
  axis : ∀ ⦃a b⦄, E a b → Axis (p a) (p b)
  /-- Distinct unordered edges meet only at shared endpoints. -/
  meet : ∀ ⦃a b c d⦄, E a b → E c d → Compatible p a b c d

variable {p : A → X × X} {E : A → A → Prop}

/-- Two edges are compatible exactly when, for different unordered
pairs, a nonempty intersection of their boxes has equal lower and
upper corners and a common endpoint label. -/
theorem compatible_iff :
    Compatible p a b c d ↔
      s(a, b) ≠ s(c, d) →
      let l := (p a ⊓ p b) ⊔ (p c ⊓ p d)
      let u := (p a ⊔ p b) ⊓ (p c ⊔ p d)
      l ≤ u → l = u ∧ (a = c ∨ a = d ∨ b = c ∨ b = d) := by
  simp only [Compatible, Set.uIcc, Set.Icc_inter_Icc, Set.mem_Icc]
  constructor
  · intro h hn hl
    obtain ⟨v, h₁, h₂, hv⟩ := h hn _ ⟨le_rfl, hl⟩
    obtain ⟨w, h₃, h₄, hw⟩ := h hn _ ⟨hl, le_rfl⟩
    rw [ne_eq, Sym2.eq_iff] at hn
    grind
  · intro h hn z hz
    obtain ⟨he, hs⟩ := h hn (hz.1.trans hz.2)
    obtain ⟨v, h₁, h₂⟩ : ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) := by
      rcases hs with h | h | h | h
      · exact ⟨a, .inl rfl, .inl h⟩
      · exact ⟨a, .inl rfl, .inr h⟩
      · exact ⟨b, .inr rfl, .inl h⟩
      · exact ⟨b, .inr rfl, .inr h⟩
    have hv : p v ∈ Set.uIcc (p a) (p b) ∩ Set.uIcc (p c) (p d) :=
      ⟨by rcases h₁ with rfl | rfl <;> simp, by rcases h₂ with rfl | rfl <;> simp⟩
    rw [Set.uIcc, Set.uIcc, Set.Icc_inter_Icc, Set.mem_Icc] at hv
    exact ⟨v, h₁, h₂, le_antisymm (hz.2.trans (he.ge.trans hv.1))
      (hv.2.trans (he.ge.trans hz.1))⟩

/-- In a chart, an endpoint of a listed edge lying in the box of another listed edge
must be one of the latter edge's endpoints. -/
theorem Chart.on_edge (h : Chart E p) (hab : E a b) (hcd : E c d) {v : A}
    (hv : v = c ∨ v = d) (hz : p v ∈ Set.uIcc (p a) (p b)) : v = a ∨ v = b := by
  by_cases he : s(a, b) = s(c, d)
  · rw [Sym2.eq_iff] at he
    grind
  obtain ⟨w, hw, hu, hp⟩ := h.meet hab hcd he (p v)
    ⟨hz, by rcases hv with rfl | rfl <;> simp⟩
  have := (h.axis hcd).1
  grind

/-- On labels used by edges, a chart is injective. -/
theorem Chart.inj (h : Chart E p) (hab : E a b) (hcd : E c d) {v w : A}
    (hv : v = a ∨ v = b) (hw : w = c ∨ w = d) (hp : p v = p w) : v = w := by
  have hz : p w ∈ Set.uIcc (p a) (p b) := by
    rw [← hp]
    rcases hv with rfl | rfl <;> simp
  have := h.on_edge hab hcd hw hz
  have := (h.axis hab).1
  grind

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
