/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.EndomorphismRealization.IntegralMatrices
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Actual tensor coordinates for the integral matrix realizations

Tensor the rank-two integer module on the right by ZMod2. The native product
and unit tensor isomorphisms identify the coefficient object with two copies
of ZMod2. The original coefficient unit sends a vector to its tensor with1.
The Jordan matrix becomes [[0,1],[0,0]], twice the identity becomes zero,
and the identity remains the identity. These are formulas for the actual
coefficient-image morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace MixedComplex.EndomorphismRealization.IntegralTensorCoordinates

open IntegralMatrices

/-- The coefficient module ZMod2 over the integers. -/
abbrev T : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)

/-- The actual right-tensor coefficient functor. -/
abbrev F : ModuleCat ℤ ⥤ ModuleCat ℤ := tensorRight T

/-- The two-coordinate coefficient module. -/
abbrev W : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2 × ZMod 2)

/-- Tensoring a vector with1 defines an actual natural coefficient unit. -/
def unit : 𝟭 (ModuleCat ℤ) ⟶ F where
  app X := ModuleCat.ofHom ((TensorProduct.mk ℤ X (ZMod 2)).flip (1 : ZMod 2))
  naturality X Y f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (f x) ⊗ₜ[ℤ] (1 : ZMod 2) = (f x) ⊗ₜ[ℤ] (1 : ZMod 2)
    rfl

/-- The coefficient unit retains the actual pure tensor. -/
@[simp]
lemma unit_apply (X : ModuleCat ℤ) (x : X) :
    unit.app X x = x ⊗ₜ[ℤ] (1 : ZMod 2) :=
  rfl

/-- The native tensor product and unit charts give the actual pair-coordinate isomorphism. -/
def pairTensorIso : F.obj V ≅ W :=
  ((TensorProduct.prodLeft ℤ ℤ ℤ ℤ (ZMod 2)).trans
    ((TensorProduct.lid ℤ (ZMod 2)).prodCongr
      (TensorProduct.lid ℤ (ZMod 2)))).toModuleIso

/-- The coordinate chart has the native pure-tensor formula. -/
lemma pairTensorIso_tmul (x : V) (t : ZMod 2) :
    pairTensorIso.hom (x ⊗ₜ[ℤ] t) = (x.1 • t, x.2 • t) := by
  rcases x with ⟨a, b⟩
  change (TensorProduct.lid ℤ (ZMod 2)
      ((TensorProduct.prodLeft ℤ ℤ ℤ ℤ (ZMod 2)) ((a, b) ⊗ₜ[ℤ] t)).1,
    TensorProduct.lid ℤ (ZMod 2)
      ((TensorProduct.prodLeft ℤ ℤ ℤ ℤ (ZMod 2)) ((a, b) ⊗ₜ[ℤ] t)).2) =
    (a • t, b • t)
  rw [TensorProduct.prodLeft_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul]

/-- The coefficient unit becomes the two integer scalar coordinates. -/
lemma pairTensorIso_unit (x : V) :
    pairTensorIso.hom (unit.app V x) = (x.1 • (1 : ZMod 2), x.2 • (1 : ZMod 2)) := by
  rw [unit_apply, pairTensorIso_tmul]

/-- Twice every coefficient is zero. -/
lemma two_smul_coefficient (t : ZMod 2) : (2 : ℤ) • t = 0 :=
  (show ∀ t : ZMod 2, (2 : ℤ) • t = 0 by decide) t

/-- The coefficient image of every module has additive exponent two. -/
lemma tensor_double_zero (X : ModuleCat ℤ) (x : F.obj X) : x + x = 0 := by
  change (x : X ⊗[ℤ] ZMod 2) + x = 0
  induction x using TensorProduct.inductionOn with
  | tmul z t =>
      have ht : t + t = 0 := by
        simpa only [two_smul] using two_smul_coefficient t
      rw [← TensorProduct.tmul_add, ht, TensorProduct.tmul_zero]
  | add x y hx hy =>
      rw [add_add_add_comm, hx, hy, zero_add]

/-- The reduced Jordan matrix [[0,1],[0,0]]. -/
def reducedJordan : W ⟶ W := ModuleCat.ofHom
  { toFun := fun x => (x.2, 0)
    map_add' := by
      intro x y
      apply Prod.ext
      · rfl
      · change (0 : ZMod 2) = 0 + 0
        rw [zero_add]
    map_smul' := by
      intro r x
      apply Prod.ext
      · rfl
      · change (0 : ZMod 2) = r • (0 : ZMod 2)
        rw [smul_zero] }

/-- The reduced Jordan map has its stated coordinate formula. -/
@[simp]
lemma reducedJordan_apply (x : W) : reducedJordan x = (x.2, 0) :=
  rfl

/-- The actual tensor image of Jordan is the reduced Jordan matrix under the native chart. -/
lemma tensor_jordan_square : F.map jordan ≫ pairTensorIso.hom =
    pairTensorIso.hom ≫ reducedJordan := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul z t =>
      rcases z with ⟨a, b⟩
      change pairTensorIso.hom (jordan (a, b) ⊗ₜ[ℤ] t) =
        reducedJordan (pairTensorIso.hom ((a, b) ⊗ₜ[ℤ] t))
      rw [jordan_apply, pairTensorIso_tmul, pairTensorIso_tmul, reducedJordan_apply]
      apply Prod.ext
      · change (2 * a + b) • t = b • t
        rw [add_smul, mul_smul, two_smul_coefficient, zero_add]
      · change (2 * b) • t = 0
        rw [mul_smul, two_smul_coefficient]
  | add x y hx hy =>
      change pairTensorIso.hom (F.map jordan (x + y)) =
        reducedJordan (pairTensorIso.hom (x + y))
      simp only [map_add, hx, hy]

/-- The actual tensor image of twice the identity is zero. -/
lemma tensor_twice_zero : F.map twice = 0 := by
  rw [twice, F.map_add, F.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact tensor_double_zero V x

/-- The actual tensor image of the identity remains the identity under the coordinate chart. -/
lemma tensor_identity_square : F.map identity ≫ pairTensorIso.hom =
    pairTensorIso.hom ≫ 𝟙 W := by
  rw [identity, F.map_id, Category.id_comp, Category.comp_id]

/-- The first original Jordan image is killed by the actual coefficient unit. -/
lemma unit_jordan_first_zero : unit.app V (jordan first) = 0 := by
  have hi := (ModuleCat.mono_iff_injective pairTensorIso.hom).mp (by infer_instance)
  apply hi
  rw [pairTensorIso_unit, jordan_first, map_zero]
  change ((2 : ℤ) • (1 : ZMod 2), (0 : ℤ) • (1 : ZMod 2)) = 0
  rw [two_smul_coefficient, zero_smul]
  rfl

/-- The second original Jordan image retains the nonzero first coefficient coordinate. -/
lemma unit_jordan_second_value : pairTensorIso.hom (unit.app V (jordan second)) =
    ((1 : ZMod 2), 0) := by
  rw [pairTensorIso_unit, jordan_second]
  change ((1 : ℤ) • (1 : ZMod 2), (2 : ℤ) • (1 : ZMod 2)) = ((1 : ZMod 2), 0)
  rw [one_smul, two_smul_coefficient]

/-- The second Jordan image is not killed by the actual coefficient unit. -/
lemma unit_jordan_second_ne_zero : unit.app V (jordan second) ≠ 0 := by
  intro h
  have hv := unit_jordan_second_value
  rw [h, map_zero] at hv
  have h₁ := congrArg Prod.fst hv
  norm_num at h₁

/-- The first doubled-identity image is killed by the coefficient unit. -/
lemma unit_twice_first_zero : unit.app V (twice first) = 0 := by
  have hi := (ModuleCat.mono_iff_injective pairTensorIso.hom).mp (by infer_instance)
  apply hi
  rw [pairTensorIso_unit, twice_first, map_zero]
  change ((2 : ℤ) • (1 : ZMod 2), (0 : ℤ) • (1 : ZMod 2)) = 0
  rw [two_smul_coefficient, zero_smul]
  rfl

/-- The coefficient unit retains the first identity-image coordinate. -/
lemma unit_identity_first_value : pairTensorIso.hom (unit.app V (identity first)) =
    ((1 : ZMod 2), 0) := by
  rw [identity_apply, pairTensorIso_unit]
  change ((1 : ℤ) • (1 : ZMod 2), (0 : ℤ) • (1 : ZMod 2)) = ((1 : ZMod 2), 0)
  rw [one_smul, zero_smul]

end MixedComplex.EndomorphismRealization.IntegralTensorCoordinates
