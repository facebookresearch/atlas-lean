/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.Windmill
public import MathlibExt.GroupTheory.AmalgamSQ.Lines

/-!
# From two periodic lines to the rotation family

It is enough to check long matches of parametrized lines. This also resolves
the ambiguity that the same axis might be presented by two different translates.
-/

@[expose] public section

open scoped Pointwise

namespace MathlibExt.GroupTheory.AmalgamSQ

variable {V G : Type*} [Group G] [MulAction G V] {T : Tree V} {δ : ℕ}

/-- Two periodic lines with long translations. Matching translates on an interval
of length greater than `δ` must have the same carrier and the same chosen translation,
including when tested against the reversed parametrization. -/
structure Axes (T : Tree V) (G : Type*) [Group G] [MulAction G V] (δ : ℕ) where
  /-- The group acts by isometries. -/
  iso : T.Isometric G
  /-- The two paths. -/
  path : Bool → ℤ → V
  /-- Both paths are parametrized by distance. -/
  line : ∀ e, Line T (path e)
  /-- The two translating elements. -/
  gen : Bool → G
  /-- The periods. -/
  period : Bool → ℤ
  /-- Each element shifts its path by the specified period. -/
  shift : ∀ e, Shifts (path e) (gen e) (period e)
  /-- The periods dominate the overlap bound. -/
  long : ∀ e, 8 * δ + 12 ≤ (period e).natAbs
  /-- Agreement on a long interval identifies both the carrier and the translation. -/
  match_unique : ∀ e f (g h : G) (a b : ℤ) r c, (δ : ℤ) < b - a →
    (∀ k, a ≤ k → k ≤ b → g • path e k = h • path f (coord r c k)) →
    Set.range (fun k => g • path e k) = Set.range (fun k => h • path f k) ∧
      g * gen e * g⁻¹ = h * gen f * h⁻¹

namespace Axes

variable (D : Axes T G δ) {g h : G} {e f : Bool}

private theorem identify (hn : ¬T.Thin δ (Set.range (fun k => g • D.path e k))
    (Set.range (fun k => h • D.path f k))) :
    Set.range (fun k => g • D.path e k) = Set.range (fun k => h • D.path f k) ∧
      g * D.gen e * g⁻¹ = h * D.gen f * h⁻¹ := by
  obtain ⟨a, b, r, c, hl, he⟩ :=
    ((D.line e).smul D.iso g).align ((D.line f).smul D.iso h) hn
  exact D.match_unique e f g h a b r c hl he

private theorem same (he : Set.range (fun k => g • D.path e k) =
    Set.range (fun k => h • D.path f k)) :
    g * D.gen e * g⁻¹ = h * D.gen f * h⁻¹ := by
  refine (D.identify (e := e) (f := f) (g := g) (h := h) ?_).2
  rw [he]
  intro ht
  have hu := ht ⟨0, rfl⟩ ⟨0, rfl⟩ ⟨(δ : ℤ) + 1, rfl⟩ ⟨(δ : ℤ) + 1, rfl⟩
  rw [D.iso, (D.line f).dist] at hu
  omega

private theorem large (e : Bool) {z : ℤ} (hz : z ≠ 0) :
    8 * δ + 12 ≤ (z * D.period e).natAbs := by
  rw [Int.natAbs_mul]
  have := Nat.mul_le_mul_right (D.period e).natAbs (Int.natAbs_pos.mpr hz)
  have := D.long e
  omega

/-- All conjugates of nonzero powers on the corresponding translated axes. -/
def rotations (D : Axes T G δ) : Rotations T G δ where
  iso := D.iso
  rot A t := ∃ (g : G) (e : Bool) (z : ℤ), z ≠ 0 ∧
    Set.range (fun k => g • D.path e k) = A ∧ (g * D.gen e * g⁻¹) ^ z = t
  nonempty := by
    rintro _ _ ⟨_, _, _, _, rfl, _⟩
    exact ⟨_, ⟨0, rfl⟩⟩
  convex := by
    rintro _ _ ⟨g, e, _, _, rfl, _⟩
    exact ((D.line e).smul D.iso g).convex
  stable := by
    rintro _ _ ⟨g, e, z, _, rfl, rfl⟩
    exact (((D.shift e).conj g).power z).stable
  unbounded := by
    rintro _ _ ⟨g, e, z, hz, rfl, rfl⟩
    have := D.large e hz
    exact (((D.shift e).conj g).power z).unbounded D.iso ((D.line e).smul D.iso g) (by omega)
  long := by
    rintro _ _ ⟨g, e, z, hz, rfl, rfl⟩
    exact (((D.shift e).conj g).power z).mark ((D.line e).smul D.iso g) (D.large e hz)
  mul := by
    rintro _ _ _ ⟨g, e, z, _, rfl, rfl⟩ ⟨h, f, w, _, he, rfl⟩
    rw [D.same he, ← zpow_add]
    by_cases h0 : z + w = 0
    · exact Or.inl (by rw [h0, zpow_zero])
    · exact Or.inr ⟨g, e, _, h0, rfl, rfl⟩
  inv := by
    rintro _ _ ⟨g, e, z, hz, rfl, rfl⟩
    exact ⟨g, e, -z, neg_ne_zero.mpr hz, rfl, zpow_neg _ _⟩
  conj := by
    rintro _ _ ⟨g, e, z, hz, rfl, rfl⟩ h
    refine ⟨h * g, e, z, hz, ?_, ?_⟩
    · change _ = Set.image (h • ·) _
      rw [← Set.range_comp]
      simp only [Function.comp_def, mul_smul]
    · rw [mul_inv_rev, ← mul_assoc, mul_assoc h g, mul_assoc h (g * _), conj_zpow]
  overlap := by
    rintro _ _ _ _ ⟨g, e, _, _, rfl, _⟩ ⟨h, f, _, _, rfl, _⟩ ne
    by_contra hn
    exact ne (D.identify hn).1

theorem gen_mem (e : Bool) : D.gen e ∈ D.rotations.subgroup := by
  apply D.rotations.rot_mem_subgroup (A := Set.range (D.path e))
  exact ⟨1, e, 1, by decide, by simp, by simp⟩

end Axes
end MathlibExt.GroupTheory.AmalgamSQ
