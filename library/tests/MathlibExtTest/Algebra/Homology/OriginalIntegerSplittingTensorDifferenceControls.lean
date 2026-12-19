/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.OriginalSplittingAffineCoordinates
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Original integer splitting differences lost under the actual tensor coefficient

The native split integer row has two supplied splitting choices with
nonzero twice-identity difference. Tensor-right by ZMod two kills
that original difference and identifies the two mapped splittings.
Each mapped splitting remains actual native splitting data. Thus
coefficient preservation of split short exactness does not imply
reflection of original choice coordinates.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OriginalIntegerSplittingTensorDifferenceControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex MonoidalCategory
open CategoryTheory.ShortComplex.Splitting

abbrev C := ModuleCat.{0} ℤ
abbrev Z : C := ModuleCat.of ℤ ℤ
abbrev T : C := ModuleCat.of ℤ (ZMod 2)
abbrev H : C ⥤ C := tensorRight T

/-- The original integer row retains the native biproduct inclusion and projection. -/
abbrev S : ShortComplex C :=
  ShortComplex.mk (biprod.inl : Z ⟶ Z ⊞ Z) (biprod.snd : Z ⊞ Z ⟶ Z) (by simp)

/-- The initial integer splitting is the actual native biproduct splitting. -/
abbrev initial : S.Splitting := Splitting.ofHasBinaryBiproduct Z Z

/-- The original nonzero affine coordinate is integer multiplication by two. -/
def twice : Z ⟶ Z := 𝟙 Z + 𝟙 Z

/-- The actual second original splitting uses its chosen twice-identity coordinate. -/
def second : S.Splitting := originalModify initial twice

/-- Original multiplication by two is nonzero on the integer unit. -/
theorem twice_ne_zero : twice ≠ 0 := by
  intro h
  have hx := congrArg (fun a : Z ⟶ Z => a.hom (1 : ℤ)) h
  norm_num [twice] at hx

/-- The two actual original integer splitting choices are distinct. -/
theorem second_ne_initial : second ≠ initial := by
  intro h
  have hw := congrArg (originalDifference initial) h
  rw [second, originalDifference_modify] at hw
  have hz : originalDifference initial initial = 0 :=
    (originalDifference_eq_zero_iff initial initial).mpr rfl
  rw [hz] at hw
  exact twice_ne_zero hw

/-- The actual nonflat tensor coefficient kills the original twice-identity coordinate. -/
theorem tensor_twice_zero : H.map twice = 0 := by
  rw [twice, H.map_add, H.map_id]
  apply (cancel_mono (λ_ T).hom).mp
  simp only [Preadditive.add_comp, Category.id_comp, Limits.zero_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (λ_ T).hom.hom x + (λ_ T).hom.hom x = 0
  rw [← two_mul]
  norm_num

/-- The actual mapped original splitting difference vanishes under tensor-right. -/
theorem tensor_originalDifference_zero :
    originalDifference (initial.map H) (second.map H) = 0 := by
  rw [← map_originalDifference, second, originalDifference_modify, tensor_twice_zero]

/-- The actual nonflat coefficient identifies the two mapped original splitting choices. -/
theorem tensor_originalSplittings_equal : initial.map H = second.map H :=
  (originalDifference_eq_zero_iff _ _).mp tensor_originalDifference_zero

/-- The original native split row remains short exact before coefficient mapping. -/
theorem original_shortExact : S.ShortExact := initial.shortExact

/-- The first actual mapped original splitting retains split short exactness under
the coefficient. -/
theorem tensor_shortExact : (S.map H).ShortExact := (initial.map H).shortExact

/-- The second actual mapped original splitting has the same retained short-exact row. -/
theorem tensor_second_shortExact : (S.map H).ShortExact := (second.map H).shortExact

/-- Actual split short exactness can be retained while original splitting choices
are not reflected. -/
theorem tensor_choice_loss_with_shortExact :
    second ≠ initial ∧ initial.map H = second.map H ∧ (S.map H).ShortExact :=
  ⟨second_ne_initial, tensor_originalSplittings_equal, tensor_shortExact⟩

end OriginalIntegerSplittingTensorDifferenceControls
