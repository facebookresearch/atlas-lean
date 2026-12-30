/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ColouredGraphReflectionRepresentation
import Mathlib.Algebra.Group.Int.Even

/-!
# Tests for integral representations from coloured graphs

Values of the reflections of two colours, related and unrelated; words in two colours which act
trivially, and which do not; and the faithfulness theorem for the infinite cyclic group acting on a
line whose edges have two unrelated colours in turn.
-/

namespace MathlibExt.GroupTheory.ColouredGraph

/-- The colours `false` and `true` with no related colours. -/
private abbrev Free (_ _ : Bool) : Prop := False

/-- The colours `false` and `true`, all related. -/
private abbrev Full (_ _ : Bool) : Prop := True

/-- The reflection of `true` changes the sign of the value `5` there. The two colours are not
related, so the value at the other colour increases by twice that value: `7 + 2 * 5 = 17`. -/
example : reflection Free true (fun c => if c then 5 else 7) = fun c => if c then -5 else 17 := by
  ext c
  cases c <;> simp [reflection_apply]

/-- The reflection of `true` changes the sign of the value `5` there. The two colours are related,
so the value `7` at the other colour stays the same. -/
example : reflection Full true (fun c => if c then 5 else 7) = fun c => if c then -5 else 7 := by
  ext c
  cases c <;> simp [reflection_apply]

/-- The two reflections commute when the colours are related. -/
example : wordMap Full [true, false, true, false] = 1 := by
  have h : reflection Full true * reflection Full false =
      reflection Full false * reflection Full true :=
    reflection_mul_comm (fun _ _ => id) trivial
  simp only [wordMap_cons, wordMap_nil, mul_one]
  rw [h, ← mul_assoc (reflection Full false), reflection_mul_self, one_mul, reflection_mul_self]

/-- The image of the constant function `1` under a word in two unrelated colours: the only negative
value is at the first letter. -/
example : wordMap Free [true, false, true, false] 1 = fun c => if c then -7 else 9 := by
  ext c
  cases c <;> simp [reflection_apply]

/-- A nonempty word in two unrelated colours which fixes the constant function `1` has two equal
neighbours. -/
example (l : List Bool) (hl : l ≠ []) (h : wordMap Free l 1 = 1) :
    ∃ l₁ c l₃, l = l₁ ++ c :: c :: l₃ := by
  obtain ⟨l₁, c, l₂, l₃, rfl, hc⟩ := exists_cancel (r := Free) (fun _ _ => id) hl h
  obtain rfl : l₂ = [] := List.eq_nil_iff_forall_not_mem.2 fun d hd => hc d hd
  exact ⟨l₁, c, l₃, by simp⟩

/-- The points of a line. -/
private structure Line where
  /-- The coordinate of a point. -/
  coord : ℤ

/-- The infinite cyclic group acts on the line, its generator by the translation by `2`. -/
private instance instMulActionLine : MulAction (Multiplicative ℤ) Line where
  smul g x := ⟨2 * g.toAdd + x.coord⟩
  one_smul x := by
    change Line.mk _ = x
    simp
  mul_smul g h x := by
    change Line.mk (2 * (g * h).toAdd + x.coord) =
      Line.mk (2 * g.toAdd + (2 * h.toAdd + x.coord))
    simp [mul_add, add_assoc]

/-- The edge between `n` and `n + 1` has the colour `true` if `n` is even, and `false` if not. -/
private def Step (x : Line) (c : Bool) (y : Line) : Prop :=
  (y.coord = x.coord + 1 ∧ (c = true ↔ Even x.coord)) ∨
    (x.coord = y.coord + 1 ∧ (c = true ↔ Even y.coord))

/-- The product of the reflections of two unrelated colours has infinite order. -/
example : Function.Injective
    (zpowersHom ((Bool → ℤ) ≃ₗ[ℤ] (Bool → ℤ)) (wordMap Free [true, false])) := by
  refine injective_of_path (r := Free) (act := 1) (step := Step) (fun _ _ => id)
    (fun _ _ _ => Iff.rfl) ?_ (fun _ _ _ h => h.symm) ?_ (fun _ _ _ _ _ _ _ h => h.elim)
    (S := {Multiplicative.ofAdd 1}) ?_ ⟨0⟩ ?_ _ ?_
  · intro g x c y h
    change (2 * g.toAdd + y.coord = 2 * g.toAdd + x.coord + 1 ∧
      (c = true ↔ Even (2 * g.toAdd + x.coord))) ∨
        (2 * g.toAdd + x.coord = 2 * g.toAdd + y.coord + 1 ∧
          (c = true ↔ Even (2 * g.toAdd + y.coord)))
    have h₁ : ∀ n : ℤ, Even (2 * g.toAdd + n) ↔ Even n := fun n => by simp [Int.even_add]
    rw [h₁, h₁]
    exact h.imp (fun h => ⟨by omega, h.2⟩) (fun h => ⟨by omega, h.2⟩)
  · rintro ⟨x⟩ c ⟨y⟩ ⟨z⟩ (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) (⟨h₃, h₄⟩ | ⟨h₃, h₄⟩) <;> simp only at h₁ h₂ h₃ h₄
    · have := h₂.symm.trans h₄
      rw [h₁, Int.even_add_one] at this
      exact (iff_not_self this).elim
    · exact congrArg Line.mk (by omega)
    · exact congrArg Line.mk (by omega)
    · have := h₂.symm.trans h₄
      rw [h₃, Int.even_add_one] at this
      exact (iff_not_self this.symm).elim
  · rw [← Subgroup.zpowers_eq_closure, Subgroup.eq_top_iff']
    intro g
    exact ⟨g.toAdd, by
      change Multiplicative.ofAdd 1 ^ g.toAdd = g
      rw [← ofAdd_zsmul]
      simp⟩
  · intro g h
    have : 2 * g.toAdd + 0 = 0 := congrArg Line.coord h
    exact Multiplicative.toAdd.injective (by simpa using this)
  · rintro _ rfl
    refine ⟨[true, false], .cons (v := ⟨1⟩) (Or.inl ⟨rfl, by simp⟩)
      (.cons (v := ⟨2⟩) (Or.inl ⟨rfl, by simp⟩) (.nil _)), ?_⟩
    have : translation (C := Bool) (1 : Multiplicative ℤ →* Equiv.Perm Bool)
        (Multiplicative.ofAdd 1) = 1 := by
      ext v c
      simp [translation_apply]
    rw [this, mul_one]
    simp

end MathlibExt.GroupTheory.ColouredGraph
