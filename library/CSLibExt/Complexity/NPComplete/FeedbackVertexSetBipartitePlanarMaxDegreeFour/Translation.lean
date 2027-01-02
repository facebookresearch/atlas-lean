/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Stencil
import Mathlib.Tactic.Linarith

/-!
# Combining translated incidence drawings

A segment of the stencil can meet the boundary of its box only at its second endpoint.
Interiors of different boxes are disjoint from each other's closed boxes. Thus the only
possible intersections across boxes occur at endpoints of both segments.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

open Grid

/-- Translation of row `i`, column `j` in the integer grid, with rows increasing downward. -/
@[expose] public def base (z : ℕ × ℕ) : Point := (1080 * z.2, -1080 * z.1)

/-- The integer placement of a center identifies both its cell and its local index. -/
public theorem placed_inj {z w : ℕ × ℕ} {a b : Var ⊕ Row}
    (he : base z + center a = base w + center b) : z = w ∧ a = b := by
  have ha := center_bounds a
  have hb := center_bounds b
  have hz : z = w := by
    have h := he
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, base] at h
    exact Prod.ext (by omega) (by omega)
  subst w
  exact ⟨rfl, center_inj (add_left_cancel he)⟩

/-- Interpreting a sum of integer points adds the two plane vectors. -/
public theorem plane_add (a b : Point) : plane (a + b) = plane a + plane b := by
  apply Complex.ext <;> simp [plane]

private def box (z : ℕ × ℕ) (x : ℂ) : Prop :=
  (-108 + (base z).1 ≤ x.re ∧ x.re ≤ 972 + (base z).1) ∧
    (-108 + (base z).2 ≤ x.im ∧ x.im ≤ 972 + (base z).2)

private def inner (z : ℕ × ℕ) (x : ℂ) : Prop :=
  (-108 + (base z).1 < x.re ∧ x.re < 972 + (base z).1) ∧
    (-108 + (base z).2 < x.im ∧ x.im < 972 + (base z).2)

private theorem inside_only {z w : ℕ × ℕ} {x : ℂ} (h : inner z x) (k : box w x) : z = w := by
  have x₁ : (base z).1 - (base w).1 < 1080 := by
    have h' : ((base z).1 : ℝ) - (base w).1 < 1080 := by linarith [h.1.1, k.1.2]
    exact_mod_cast h'
  have x₂ : (base w).1 - (base z).1 < 1080 := by
    have h' : ((base w).1 : ℝ) - (base z).1 < 1080 := by linarith [h.1.2, k.1.1]
    exact_mod_cast h'
  have y₁ : (base z).2 - (base w).2 < 1080 := by
    have h' : ((base z).2 : ℝ) - (base w).2 < 1080 := by linarith [h.2.1, k.2.2]
    exact_mod_cast h'
  have y₂ : (base w).2 - (base z).2 < 1080 := by
    have h' : ((base w).2 : ℝ) - (base z).2 < 1080 := by linarith [h.2.2, k.2.1]
    exact_mod_cast h'
  simp only [base] at x₁ x₂ y₁ y₂
  exact Prod.ext (by omega) (by omega)

private theorem bound {z : ℕ × ℕ} {e : Point × Point} (he : e ∈ stencil) {x : ℂ}
    (hx : x ∈ segment ℝ (plane (base z + e.1)) (plane (base z + e.2))) :
    box z x ∧ (inner z x ∨ x = plane (base z + e.2)) := by
  obtain ⟨ha, hb, hs⟩ := bounds e he
  have ha' : box z (plane (base z + e.1)) := by
    simp only [box, plane, Prod.fst_add, Prod.snd_add, Int.cast_add]
    exact_mod_cast (show (-108 + (base z).1 ≤ (base z).1 + e.1.1 ∧
      (base z).1 + e.1.1 ≤ 972 + (base z).1) ∧ (-108 + (base z).2 ≤ (base z).2 + e.1.2 ∧
      (base z).2 + e.1.2 ≤ 972 + (base z).2) from by omega)
  have hb' : box z (plane (base z + e.2)) := by
    simp only [box, plane, Prod.fst_add, Prod.snd_add, Int.cast_add]
    exact_mod_cast (show (-108 + (base z).1 ≤ (base z).1 + e.2.1 ∧
      (base z).1 + e.2.1 ≤ 972 + (base z).1) ∧ (-108 + (base z).2 ≤ (base z).2 + e.2.2 ∧
      (base z).2 + e.2.2 ≤ 972 + (base z).2) from by omega)
  rcases hs with hs | hs
  · rw [hs, segment_same, Set.mem_singleton_iff] at hx
    exact ⟨hx.symm ▸ hb', .inr hx⟩
  have hi : inner z (plane (base z + e.1)) := by
    simp only [inner, plane, Prod.fst_add, Prod.snd_add, Int.cast_add]
    exact_mod_cast (show (-108 + (base z).1 < (base z).1 + e.1.1 ∧
      (base z).1 + e.1.1 < 972 + (base z).1) ∧ (-108 + (base z).2 < (base z).2 + e.1.2 ∧
      (base z).2 + e.1.2 < 972 + (base z).2) from by omega)
  obtain ⟨s, t, hs, ht, heq, rfl⟩ := hx
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_add] at heq
    simpa [heq] using hb'
  have mix {a b u v : ℝ} (h : a < u ∧ u < b) (k : a ≤ v ∧ v ≤ b) :
      a < s * u + t * v ∧ s * u + t * v < b := by
    constructor
    · nlinarith only [mul_lt_mul_of_pos_left h.1 hs, mul_le_mul_of_nonneg_left k.1 ht,
        congrArg (· * a) heq]
    · nlinarith only [mul_lt_mul_of_pos_left h.2 hs, mul_le_mul_of_nonneg_left k.2 ht,
        congrArg (· * b) heq]
  have u := mix hi.1 hb'.1
  have v := mix hi.2 hb'.2
  simp only [box, inner, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul]
  exact ⟨⟨⟨u.1.le, u.2.le⟩, v.1.le, v.2.le⟩, .inl ⟨u, v⟩⟩

private theorem pair {z w : ℕ × ℕ} {e f : Point × Point} (he : e ∈ stencil) (hf : f ∈ stencil)
    (hac : base z + e.1 ≠ base w + f.1) (had : base z + e.1 ≠ base w + f.2)
    (hbc : base z + e.2 ≠ base w + f.1) (hbd : base z + e.2 ≠ base w + f.2) :
    Disjoint (segment ℝ (plane (base z + e.1)) (plane (base z + e.2)))
      (segment ℝ (plane (base w + f.1)) (plane (base w + f.2))) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  by_cases h : z = w
  · subst w
    have dis := local_disjoint he hf (fun h => hac (by rw [h])) (fun h => had (by rw [h]))
      (fun h => hbc (by rw [h])) (fun h => hbd (by rw [h]))
    obtain ⟨u, rfl⟩ : ∃ u, x = plane (base z) + u :=
      ⟨x - plane (base z), (add_sub_cancel _ _).symm⟩
    rw [plane_add, plane_add, mem_segment_translate] at hx hy
    exact Set.disjoint_left.mp dis hx hy
  obtain ⟨a, b⟩ := bound he hx
  obtain ⟨c, d⟩ := bound hf hy
  have h₁ := b.resolve_left fun hi => h (inside_only hi c)
  have h₂ := d.resolve_left fun hi => h (inside_only hi a).symm
  apply hbd
  have hi := h₁.symm.trans h₂
  exact Prod.ext (Int.cast_injective (α := ℝ) (congrArg Complex.re hi))
    (Int.cast_injective (α := ℝ) (congrArg Complex.im hi))

/-- An injective integer placement is clear if every stroke, in either order, is a stencil
entry translated by `base z` for some grid cell `z : ℕ × ℕ`. -/
public theorem clear_of_stencil {V : Type} {R : V → V → Prop} {p : V → Point}
    (hi : Function.Injective p) (ht : ∀ a b, Stroke R a b → ∃ z, ∃ e ∈ stencil,
      (p a = base z + e.1 ∧ p b = base z + e.2) ∨
      (p b = base z + e.1 ∧ p a = base z + e.2)) : Clear R (plane ∘ p) := by
  intro a b c d hab hcd hac had hbc hbd
  obtain ⟨z, e, he, h⟩ := ht a b hab
  obtain ⟨w, f, hf, k⟩ := ht c d hcd
  have h₁ := hi.ne hac
  have h₂ := hi.ne had
  have h₃ := hi.ne hbc
  have h₄ := hi.ne hbd
  simp only [Function.comp_apply]
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rcases k with ⟨hc, hd⟩ | ⟨hd, hc⟩ <;>
    rw [ha, hb, hc, hd] <;> simp only [ha, hb, hc, hd] at h₁ h₂ h₃ h₄
  · exact pair he hf h₁ h₂ h₃ h₄
  · rw [segment_symm ℝ (plane (base w + f.2))]
    exact pair he hf h₂ h₁ h₄ h₃
  · rw [segment_symm ℝ (plane (base z + e.2))]
    exact pair he hf h₃ h₄ h₁ h₂
  · rw [segment_symm ℝ (plane (base z + e.2)), segment_symm ℝ (plane (base w + f.2))]
    exact pair he hf h₄ h₃ h₂ h₁

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell
