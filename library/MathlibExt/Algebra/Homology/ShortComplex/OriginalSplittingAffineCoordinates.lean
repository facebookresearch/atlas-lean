/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingDifference

/-!
# Affine coordinates for splittings

A map `a : S.X₃ ⟶ S.X₁` modifies the section of `s` by `a ≫ S.f`
and its retraction by `-S.g ≫ a`. Modification and difference are
inverse bijections between splittings of `S` and endpoint maps after
choosing a base splitting.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S : ShortComplex C}

/-- Modify a splitting by `a : S.X₃ ⟶ S.X₁`, adding `a ≫ S.f` to its section and subtracting
`S.g ≫ a` from its retraction. -/
def modify (s : S.Splitting) (a : S.X₃ ⟶ S.X₁) : S.Splitting where
  r := s.r - S.g ≫ a
  s := s.s + a ≫ S.f
  f_r := by
    rw [Preadditive.comp_sub, s.f_r, ← Category.assoc, S.zero,
      Limits.zero_comp, sub_zero]
  s_g := by
    rw [Preadditive.add_comp, s.s_g, Category.assoc, S.zero,
      Limits.comp_zero, add_zero]
  id := by
    rw [Preadditive.sub_comp, Preadditive.comp_add]
    calc
      s.r ≫ S.f - (S.g ≫ a) ≫ S.f + (S.g ≫ s.s + S.g ≫ (a ≫ S.f)) =
          s.r ≫ S.f + S.g ≫ s.s := by
        rw [Category.assoc]
        abel
      _ = 𝟙 _ := s.id

/-- The section of the modified splitting is `s.s + a ≫ S.f`. -/
theorem modify_section (s : S.Splitting) (a : S.X₃ ⟶ S.X₁) :
    (modify s a).s = s.s + a ≫ S.f := rfl

/-- The retraction of the modified splitting is `s.r - S.g ≫ a`. -/
theorem modify_retraction (s : S.Splitting) (a : S.X₃ ⟶ S.X₁) :
    (modify s a).r = s.r - S.g ≫ a := rfl

/-- The difference between `s` and its modification by `a` is `a`. -/
theorem difference_modify (s : S.Splitting) (a : S.X₃ ⟶ S.X₁) :
    difference s (modify s a) = a := by
  rw [difference, modify_section, add_sub_cancel_left,
    Category.assoc, s.f_r, Category.comp_id]

/-- Modifying `s` by its difference from `t` gives `t`. -/
theorem modify_difference (s t : S.Splitting) :
    modify s (difference s t) = t := by
  apply ext_s
  exact (section_eq_add_difference s t).symm

/-- Splittings of `S` are in bijection with `S.X₃ ⟶ S.X₁` after choosing a base splitting. -/
def equivHom (s : S.Splitting) : S.Splitting ≃ (S.X₃ ⟶ S.X₁) where
  toFun t := difference s t
  invFun a := modify s a
  left_inv := modify_difference s
  right_inv := difference_modify s

/-- Successive modifications by `a` and `b` equal modification by `a + b`. -/
theorem modify_add (s : S.Splitting) (a b : S.X₃ ⟶ S.X₁) :
    modify (modify s a) b = modify s (a + b) := by
  apply ext_s
  simp only [modify_section, Preadditive.add_comp, add_assoc]

variable {D : Type uD} [Category.{vD} D] [Preadditive D]
  (H : C ⥤ D) [H.Additive]

/-- An additive functor preserves modification of a splitting. -/
theorem map_modify (s : S.Splitting) (a : S.X₃ ⟶ S.X₁) :
    (modify s a).map H = modify (s.map H) (H.map a) := by
  apply ext_s
  change H.map (s.s + a ≫ S.f) = H.map s.s + H.map a ≫ H.map S.f
  rw [H.map_add, H.map_comp]

end CategoryTheory.ShortComplex.Splitting
