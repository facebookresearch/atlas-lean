/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Factors
public import Mathlib.GroupTheory.DoubleCoset
import MathlibExt.GroupTheory.DoubleCosetCard
import Mathlib.Tactic.Group

/-!
# First-type double cosets

For a malnormal subgroup, a double coset outside the subgroup that
contains its inverse has a representative squaring to one. This lets
the first-type letters of the square be chosen so that on the set of
these letters and their inverses the double coset determines the letter.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open DoubleCoset

variable {G Q H : Type} [Group G] [Group Q] [Group H] {M U : Subgroup G} {t w x y : G}

/-- An injective homomorphism reflects double coset equality for the
image subgroup, by `DoubleCoset.eq`. -/
theorem reflect_cosets {f : G →* Q} (inj : Function.Injective f)
    (e : mk (M.map f) (M.map f) (f x) = mk (M.map f) (M.map f) (f y)) :
    mk M M x = mk M M y := by
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, he⟩ := DoubleCoset.eq.mp e
  exact DoubleCoset.eq.mpr ⟨a, ha, b, hb, inj (by rw [map_mul, map_mul, he])⟩

private theorem choose_involution (mal : MalnormalIn ⊤ M) (hw : w ∉ M)
    (eq : mk M M w = mk M M w⁻¹) :
    ∃ x, mk M M w = mk M M x ∧ x⁻¹ = x := by
  obtain ⟨a, ha, b, hb, e⟩ := DoubleCoset.eq.mp eq
  let x := w * a
  have ne : x ∉ M := fun h => hw ((M.mul_mem_cancel_right ha).mp h)
  have sq : x * x ∈ M := by
    have h : x * x = b⁻¹ * a := by
      calc
        _ = w * (a * w * b) * b⁻¹ * a := by unfold x; group
        _ = b⁻¹ * a := by rw [← e]; group
    rw [h]
    exact M.mul_mem (M.inv_mem hb) ha
  have one : x * x = 1 := by
    by_contra hn
    exact ne (mal (Subgroup.mem_top x) sq hn (by
      rw [show x * (x * x) * x⁻¹ = x * x by group]
      exact sq))
  exact ⟨x, DoubleCoset.eq.mpr ⟨1, M.one_mem, a, ha, by simp [x]⟩,
    (eq_inv_of_mul_eq_one_right one).symm⟩

/-- First-type data for a square. Both letters lie outside the twist
subgroup, in distinct double cosets. The first is self-inverse, and the
second is self-inverse whenever its double coset contains its inverse. -/
structure Sides (M : Subgroup G) (t w : G) : Prop where
  /-- The first letter is self-inverse. -/
  inv : t⁻¹ = t
  /-- The first letter is outside the twist subgroup. -/
  left : t ∉ M
  /-- The second letter is outside the twist subgroup. -/
  right : w ∉ M
  /-- The letters lie in different double cosets. -/
  apart : mk M M t ≠ mk M M w
  /-- Inversion symmetry of the second double coset is realized by the letter. -/
  symmetric : mk M M w = mk M M w⁻¹ → w⁻¹ = w

/-- Given a self-inverse letter outside a malnormal subgroup and a different
double coset outside that subgroup, choose a representative of the latter meeting
the square conditions. -/
theorem choose_sides (mal : MalnormalIn ⊤ M) (inv : t⁻¹ = t) (ht : t ∉ M) (hw : w ∉ M)
    (apart : mk M M t ≠ mk M M w) : ∃ y, mk M M w = mk M M y ∧ Sides M t y := by
  by_cases e : mk M M w = mk M M w⁻¹
  · obtain ⟨y, hy, ey⟩ := choose_involution mal hw e
    refine ⟨y, hy, inv, ht, ?_, fun k => apart (k.trans hy.symm), fun _ => ey⟩
    intro h
    obtain ⟨a, ha, b, hb, eq⟩ := DoubleCoset.eq.mp hy.symm
    exact hw (eq.symm ▸ M.mul_mem (M.mul_mem ha h) hb)
  exact ⟨w, rfl, inv, ht, hw, apart, fun k => (e k).elim⟩

/-- The first-type conditions are preserved by an injective homomorphism. -/
theorem Sides.map (h : Sides M t w) {f : G →* Q} (inj : Function.Injective f) :
    Sides (M.map f) (f t) (f w) := by
  have keep (a) (ha : a ∉ M) : f a ∉ M.map f := by
    rintro ⟨b, hb, e⟩
    exact ha (inj e ▸ hb)
  refine ⟨by rw [← map_inv, h.inv], keep t h.left, keep w h.right,
    fun e => h.apart (reflect_cosets inj e), ?_⟩
  rw [← map_inv]
  exact fun e => congrArg f (h.symmetric (reflect_cosets inj e))

/-- The possible first-type letters have distinct double cosets whenever
the letters themselves are distinct. Use `DoubleCoset.inv_doubleCoset`
to compare the inverse classes. -/
theorem Sides.unique (h : Sides M t w) (hx : x = t ∨ x = w ∨ x = w⁻¹)
    (hy : y = t ∨ y = w ∨ y = w⁻¹) (e : DoubleCoset.mk M M x = DoubleCoset.mk M M y) : x = y := by
  have ne : DoubleCoset.mk M M t ≠ DoubleCoset.mk M M w⁻¹ := by
    intro k
    apply h.apart
    have eq : doubleCoset t M M = doubleCoset w⁻¹ M M := DoubleCoset.eq''.mp k
    apply DoubleCoset.mk_eq_of_doubleCoset_eq
    calc
      doubleCoset t M M = doubleCoset t⁻¹ M M := by rw [h.inv]
      _ = doubleCoset w M M := by rw [← inv_doubleCoset, eq, inv_doubleCoset, inv_inv]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | rfl | exact (h.apart e).elim | exact (h.apart e.symm).elim | exact (ne e).elim |
      exact (ne e.symm).elim | exact (h.symmetric e).symm | exact h.symmetric e.symm

/-- If two twisted letters multiply to one, their bare letters represent
inverse double cosets. The subgroup here is the range of the twist map. -/
theorem twisted_pair {j : Bool → H →* G} {i : Bool} {a b c d : H}
    (eq : twist j i a x b * twist j i c y d = 1) :
    mk (j i).range (j i).range x⁻¹ = mk (j i).range (j i).range y := by
  refine DoubleCoset.eq.mpr ⟨_, ⟨c * b⁻¹, rfl⟩, _, ⟨a * d⁻¹, rfl⟩, ?_⟩
  rw [map_mul, map_inv, map_mul, map_inv]
  calc
    y = (j i c * (j i b)⁻¹) * x⁻¹ * j i a *
      (twist j i a x b * twist j i c y d) * (j i d)⁻¹ := by unfold twist; group
    _ = _ := by rw [eq]; group

/-- For an injective twist map with image malnormal relative to `U`, take inverse
bare letters in `U` outside that image. A trivial two-turn product forces matching
middle twists. -/
theorem matching {j : Bool → H →* G} {i : Bool} {a b c d : H}
    (inj : Function.Injective (j i)) (mal : MalnormalIn U (j i).range) (hx : x ∈ U)
    (ne : x ∉ (j i).range) (eq : twist j i a x b * twist j i c x⁻¹ d = 1) : b = c := by
  have conj : x * j i (b * c⁻¹) * x⁻¹ = j i (a * d⁻¹) := by
    rw [map_mul, map_inv, map_mul, map_inv]
    calc
      _ = j i a * (twist j i a x b * twist j i c x⁻¹ d) * (j i d)⁻¹ := by unfold twist; group
      _ = _ := by rw [eq]; group
  by_contra n
  have k : j i (b * c⁻¹) ≠ 1 := fun e => n (mul_inv_eq_one.mp (inj (e.trans (map_one _).symm)))
  exact ne (mal hx ⟨_, rfl⟩ k ⟨_, conj.symm⟩)

end MathlibExt.GroupTheory.PeriodicStabilizer
