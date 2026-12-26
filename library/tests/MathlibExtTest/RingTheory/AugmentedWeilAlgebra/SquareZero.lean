/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.SquareZero
import Mathlib.Algebra.Field.ULift
meta import Mathlib.Tactic.NormNum

/-!
# Tests for trivial and square-zero augmented Weil algebras

Over `ℚ` with carriers in `Type 1`, the examples exhibit a nonzero element of the augmentation
ideal with zero square, maps that scale or change the number of directions, the composition law,
the rank-zero isomorphism with `trivialScalar` (in both directions, with different chosen orders),
and the rank-one equivalence with `DualNumber ℚ` (in both directions). A field in `Type 1` shows
that the field universe is not fixed.
-/

open CategoryTheory AugmentedWeilAlgebra

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.SquareZero

section Generic

universe u v

variable {𝕜 : Type v} [Field 𝕜]

example (x : (trivialScalar.{u} 𝕜).carrier) : (trivialScalar 𝕜).augmentation x = x.down :=
  trivialScalar_augmentation 𝕜 x

example (r : ℕ) (z : (finiteSquareZero.{u} 𝕜 r).carrier) :
    (finiteSquareZero 𝕜 r).augmentation z = z.down.fst :=
  finiteSquareZero_augmentation 𝕜 r z

example (r : ℕ) : RingHom.ker (finiteSquareZero.{u} 𝕜 r).augmentation.toRingHom ^ 2 = ⊥ :=
  (finiteSquareZero 𝕜 r).augmentationKernel_pow_succ

example (r : ℕ) : finiteSquareZeroMap.{u} 𝕜 (LinearMap.id : (Fin r → 𝕜) →ₗ[𝕜] (Fin r → 𝕜)) =
    𝟙 (finiteSquareZero 𝕜 r) :=
  finiteSquareZeroMap_id 𝕜 r

example {r s t : ℕ} (f : (Fin r → 𝕜) →ₗ[𝕜] (Fin s → 𝕜)) (g : (Fin s → 𝕜) →ₗ[𝕜] (Fin t → 𝕜)) :
    finiteSquareZeroMap.{u} 𝕜 (g.comp f) = finiteSquareZeroMap 𝕜 f ≫ finiteSquareZeroMap 𝕜 g :=
  finiteSquareZeroMap_comp 𝕜 f g

example {r s : ℕ} (f : (Fin r → 𝕜) →ₗ[𝕜] (Fin s → 𝕜)) (z : (finiteSquareZero.{u} 𝕜 r).carrier) :
    ((forgetToCommAlgCat.map (finiteSquareZeroMap 𝕜 f)).hom z).down =
      TrivSqZeroExt.map f z.down :=
  finiteSquareZeroMap_apply 𝕜 f z

example (z : (finiteSquareZero.{u} 𝕜 0).carrier) :
    (forgetToCommAlgCat.map (finiteSquareZeroZeroIso 𝕜).hom).hom z =
      finiteSquareZeroZeroAlgEquiv 𝕜 z :=
  rfl

example (x : (trivialScalar.{u} 𝕜).carrier) :
    ((forgetToCommAlgCat.map (finiteSquareZeroZeroIso 𝕜).inv).hom x).down =
      TrivSqZeroExt.inl x.down := by
  rw [finiteSquareZeroZeroIso, forgetToCommAlgCat_map_isoMk_inv]
  exact finiteSquareZeroZeroAlgEquiv_symm_apply 𝕜 x

/-- The inverse of the rank-zero isomorphism preserves augmentations. -/
example (x : (trivialScalar.{u} 𝕜).carrier) :
    (finiteSquareZero 𝕜 0).augmentation
        ((forgetToCommAlgCat.map (finiteSquareZeroZeroIso 𝕜).inv).hom x) =
      (trivialScalar 𝕜).augmentation x :=
  DFunLike.congr_fun (augmentation_comm (finiteSquareZeroZeroIso 𝕜).inv) x

example (z : (finiteSquareZero.{u} 𝕜 1).carrier) :
    (finiteSquareZeroOneAlgEquivDualNumber 𝕜 z).fst = (finiteSquareZero 𝕜 1).augmentation z :=
  finiteSquareZeroOneAlgEquivDualNumber_augmentation 𝕜 z

example (x : DualNumber 𝕜) :
    (finiteSquareZero.{u} 𝕜 1).augmentation ((finiteSquareZeroOneAlgEquivDualNumber 𝕜).symm x) =
      x.fst :=
  finiteSquareZeroOneAlgEquivDualNumber_symm_augmentation.{u} 𝕜 x

end Generic

/-- The square-zero algebra with `r` directions over `ℚ`, with carrier in `Type 1`. -/
abbrev W (r : ℕ) : AugmentedWeilAlgebra.{1} ℚ := finiteSquareZero ℚ r

/-- The direction `(0, 1)` of `W 1`. -/
def epsilon : (W 1).carrier := ULift.up (TrivSqZeroExt.inr (fun _ => (1 : ℚ)))

example : (W 1).augmentation epsilon = 0 := rfl

example : epsilon ≠ 0 := by
  intro h
  have h' := congrArg (fun z : (W 1).carrier => z.down.snd 0) h
  exact one_ne_zero h'

example : epsilon * epsilon = 0 := by
  apply ULift.ext
  exact TrivSqZeroExt.inr_mul_inr ℚ (fun _ => (1 : ℚ)) (fun _ => (1 : ℚ))

example : IsNilpotent epsilon :=
  mem_nilradical.mp ((W 1).ker_augmentation_le_nilradical (RingHom.mem_ker.mpr rfl))

example : (W 1).order = 1 := rfl

example : (trivialScalar.{1} ℚ).order = 0 := rfl

example : RingHom.ker (trivialScalar.{1} ℚ).augmentation.toRingHom = ⊥ :=
  (RingHom.injective_iff_ker_eq_bot _).mp ULift.algEquiv.injective

/-- The element `(3, (5, 7))` of `W 2`. -/
def sample : (W 2).carrier :=
  ULift.up (3, fun i => if i = 0 then (5 : ℚ) else 7)

/-- Multiplication of both directions by `q`. -/
def scaleDirections (q : ℚ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := q • LinearMap.id

example : (W 2).augmentation sample = 3 := rfl

example :
    ((forgetToCommAlgCat.map (finiteSquareZeroMap ℚ (scaleDirections 2))).hom sample).down.fst =
      3 := by
  rw [finiteSquareZeroMap_apply, TrivSqZeroExt.fst_map]
  rfl

example :
    ((forgetToCommAlgCat.map (finiteSquareZeroMap ℚ (scaleDirections 2))).hom sample).down.snd 0 =
      10 := by
  rw [finiteSquareZeroMap_apply, TrivSqZeroExt.snd_map]
  norm_num [scaleDirections, sample]

example :
    ((forgetToCommAlgCat.map
      (finiteSquareZeroMap.{1} ℚ (scaleDirections 2) ≫
        finiteSquareZeroMap ℚ (scaleDirections 3))).hom sample).down.snd 1 = 42 := by
  rw [← finiteSquareZeroMap_comp, finiteSquareZeroMap_apply, TrivSqZeroExt.snd_map]
  norm_num [scaleDirections, sample, LinearMap.comp_apply]

/-- The projection to the first direction. -/
def firstDirection : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
  LinearMap.pi fun _ => LinearMap.proj 0

/-- The map repeating the single direction twice. -/
def repeatDirection : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi fun _ => LinearMap.proj 0

/-- A map through rank one keeps the scalar and replaces both directions by the first. -/
example :
    ((forgetToCommAlgCat.map
      (finiteSquareZeroMap.{1} ℚ firstDirection ≫ finiteSquareZeroMap ℚ repeatDirection)).hom
        sample).down.snd 1 = 5 := by
  rw [← finiteSquareZeroMap_comp, finiteSquareZeroMap_apply, TrivSqZeroExt.snd_map]
  norm_num [firstDirection, repeatDirection, sample, LinearMap.comp_apply]

example : Module.Finite ℚ (W 2).carrier := inferInstance

/-- The element `(5, ())` of `W 0`. -/
def sampleZero : (W 0).carrier := ULift.up (5, 0)

example : (finiteSquareZeroZeroAlgEquiv.{1} ℚ sampleZero).down = 5 :=
  finiteSquareZeroZeroAlgEquiv_apply ℚ sampleZero

/-- The scalar `7` of `trivialScalar ℚ`. -/
def sevenScalar : (trivialScalar.{1} ℚ).carrier := ULift.up 7

example : (((finiteSquareZeroZeroAlgEquiv.{1} ℚ).symm sevenScalar).down).fst = 7 := by
  rw [finiteSquareZeroZeroAlgEquiv_symm_apply]
  rfl

example :
    (finiteSquareZeroZeroAlgEquiv.{1} ℚ).symm (finiteSquareZeroZeroAlgEquiv ℚ sampleZero) =
      sampleZero :=
  (finiteSquareZeroZeroAlgEquiv ℚ).symm_apply_apply sampleZero

example (z : (trivialScalar.{1} ℚ).carrier) :
    finiteSquareZeroZeroAlgEquiv ℚ ((finiteSquareZeroZeroAlgEquiv ℚ).symm z) = z :=
  (finiteSquareZeroZeroAlgEquiv ℚ).apply_symm_apply z

example : (finiteSquareZeroZeroIso.{1} ℚ).hom ≫ (finiteSquareZeroZeroIso ℚ).inv = 𝟙 (W 0) :=
  (finiteSquareZeroZeroIso ℚ).hom_inv_id

example : (finiteSquareZeroZeroIso.{1} ℚ).inv ≫ (finiteSquareZeroZeroIso ℚ).hom =
    𝟙 (trivialScalar.{1} ℚ) :=
  (finiteSquareZeroZeroIso ℚ).inv_hom_id

/-- Isomorphic augmented Weil algebras may carry different chosen orders. -/
example : (W 0).order ≠ (trivialScalar.{1} ℚ).order := by
  decide

/-- The element `3 + 5 ε` of `W 1`. -/
def sampleOne : (W 1).carrier := ULift.up (3, fun _ => (5 : ℚ))

example : (finiteSquareZeroOneAlgEquivDualNumber.{1} ℚ sampleOne).fst = 3 :=
  finiteSquareZeroOneAlgEquivDualNumber_augmentation.{1} ℚ sampleOne

example : (finiteSquareZeroOneAlgEquivDualNumber.{1} ℚ sampleOne).snd = 5 :=
  finiteSquareZeroOneAlgEquivDualNumber_snd.{1} ℚ sampleOne

example (x : DualNumber ℚ) (i : Fin 1) :
    ((finiteSquareZeroOneAlgEquivDualNumber.{1} ℚ).symm x).down.snd i = x.snd :=
  finiteSquareZeroOneAlgEquivDualNumber_symm_snd.{1} ℚ x i

example (x : DualNumber ℚ) :
    (W 1).augmentation ((finiteSquareZeroOneAlgEquivDualNumber ℚ).symm x) = x.fst :=
  finiteSquareZeroOneAlgEquivDualNumber_symm_augmentation.{1} ℚ x

example (z : DualNumber ℚ) :
    finiteSquareZeroOneAlgEquivDualNumber.{1} ℚ ((finiteSquareZeroOneAlgEquivDualNumber ℚ).symm z) =
      z :=
  (finiteSquareZeroOneAlgEquivDualNumber.{1} ℚ).apply_symm_apply z

example (z : (W 1).carrier) :
    (finiteSquareZeroOneAlgEquivDualNumber.{1} ℚ).symm (finiteSquareZeroOneAlgEquivDualNumber ℚ z) =
      z :=
  (finiteSquareZeroOneAlgEquivDualNumber.{1} ℚ).symm_apply_apply z

/-- A field in `Type 1`, with carrier universe parameter `0`. -/
example : (finiteSquareZero.{0} (ULift.{1} ℚ) 1).order = 1 := rfl

example (z : (finiteSquareZero.{0} (ULift.{1} ℚ) 1).carrier) :
    (finiteSquareZeroOneAlgEquivDualNumber (ULift.{1} ℚ) z).fst =
      (finiteSquareZero (ULift.{1} ℚ) 1).augmentation z :=
  finiteSquareZeroOneAlgEquivDualNumber_augmentation _ z

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.SquareZero
