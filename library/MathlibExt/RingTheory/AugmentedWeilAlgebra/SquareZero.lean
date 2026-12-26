/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.AugmentedWeilAlgebra.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Trivial and square-zero augmented Weil algebras

* `AugmentedWeilAlgebra.trivialScalar 𝕜`: the field itself, with carrier `ULift.{u} 𝕜`,
  augmentation `x ↦ x.down` and order `0`.
* `AugmentedWeilAlgebra.finiteSquareZero 𝕜 r`: the trivial square-zero extension `𝕜 ⊕ 𝕜 ^ r`,
  with carrier `ULift.{u} (TrivSqZeroExt 𝕜 (Fin r → 𝕜))`, product
  `(a, v) * (b, w) = (a * b, a • w + b • v)`, augmentation `(a, v) ↦ a` and order `1`.
* `AugmentedWeilAlgebra.finiteSquareZeroMap f`: the morphism `(a, v) ↦ (a, f v)` induced by a
  linear map `f : (Fin r → 𝕜) →ₗ[𝕜] (Fin s → 𝕜)`; it preserves identities and composition.
* For `r = 0`, an isomorphism `finiteSquareZero 𝕜 0 ≅ trivialScalar 𝕜`; for `r = 1`, an algebra
  equivalence of the carrier with `DualNumber 𝕜`. Both are given with their inverses and preserve
  the augmentations in both directions.
-/

@[expose] public section

open CategoryTheory

namespace AugmentedWeilAlgebra

universe u v

variable (𝕜 : Type v) [Field 𝕜]

/-- The field `𝕜` as an augmented Weil algebra over itself: carrier `ULift.{u} 𝕜`, augmentation
`ULift.algEquiv : ULift.{u} 𝕜 ≃ₐ[𝕜] 𝕜` (that is, `x ↦ x.down`) and order `0`. -/
def trivialScalar : AugmentedWeilAlgebra.{u} 𝕜 where
  carrier := CommAlgCat.of 𝕜 (ULift.{u} 𝕜)
  augmentation := ULift.algEquiv.toAlgHom
  moduleFinite := inferInstance
  order := 0
  augmentationKernel_pow_succ := by
    rw [zero_add, pow_one]
    exact (RingHom.injective_iff_ker_eq_bot _).mp ULift.algEquiv.injective

/-- `(trivialScalar 𝕜).augmentation x = x.down`. -/
@[simp]
theorem trivialScalar_augmentation (x : (trivialScalar.{u} 𝕜).carrier) :
    (trivialScalar 𝕜).augmentation x = x.down := rfl

/-- The trivial square-zero extension `𝕜 ⊕ 𝕜 ^ r` as an augmented Weil algebra: carrier
`ULift.{u} (TrivSqZeroExt 𝕜 (Fin r → 𝕜))`, in which `(a, v) * (b, w) = (a * b, a • w + b • v)`,
augmentation `z ↦ z.down.fst` and order `1`. -/
def finiteSquareZero (r : ℕ) : AugmentedWeilAlgebra.{u} 𝕜 where
  carrier := CommAlgCat.of 𝕜 (ULift.{u} (TrivSqZeroExt 𝕜 (Fin r → 𝕜)))
  augmentation := (TrivSqZeroExt.fstHom 𝕜 𝕜 (Fin r → 𝕜)).comp ULift.algEquiv.toAlgHom
  moduleFinite := by
    have : Module.Finite 𝕜 (TrivSqZeroExt 𝕜 (Fin r → 𝕜)) :=
      inferInstanceAs <| Module.Finite 𝕜 (𝕜 × (Fin r → 𝕜))
    infer_instance
  order := 1
  augmentationKernel_pow_succ := by
    have hsq := TrivSqZeroExt.kerIdeal_sq 𝕜 (Fin r → 𝕜)
    change RingHom.ker (TrivSqZeroExt.fstHom 𝕜 𝕜 (Fin r → 𝕜)).toRingHom ^ 2 = ⊥ at hsq
    have hinj : RingHom.ker (ULift.algEquiv.toAlgHom :
        ULift.{u} (TrivSqZeroExt 𝕜 (Fin r → 𝕜)) →ₐ[𝕜] TrivSqZeroExt 𝕜 (Fin r → 𝕜)).toRingHom = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp ULift.algEquiv.injective
    change RingHom.ker ((TrivSqZeroExt.fstHom 𝕜 𝕜 (Fin r → 𝕜)).toRingHom.comp
      (ULift.algEquiv.toAlgHom :
        ULift.{u} (TrivSqZeroExt 𝕜 (Fin r → 𝕜)) →ₐ[𝕜] TrivSqZeroExt 𝕜 (Fin r → 𝕜)).toRingHom) ^ 2 = ⊥
    rw [← RingHom.comap_ker]
    refine le_bot_iff.mp ((Ideal.le_comap_pow _ 2).trans ?_)
    rw [hsq, ← RingHom.ker_eq_comap_bot, hinj]

/-- `(finiteSquareZero 𝕜 r).augmentation z = z.down.fst`. -/
@[simp]
theorem finiteSquareZero_augmentation (r : ℕ) (z : (finiteSquareZero.{u} 𝕜 r).carrier) :
    (finiteSquareZero 𝕜 r).augmentation z = z.down.fst := rfl

/-- For a `𝕜`-linear map `f : (Fin r → 𝕜) →ₗ[𝕜] (Fin s → 𝕜)`, the morphism
`finiteSquareZero 𝕜 r ⟶ finiteSquareZero 𝕜 s` whose algebra map sends `ULift.up z` to
`ULift.up (TrivSqZeroExt.map f z)`, that is, `(a, v) ↦ (a, f v)`. -/
def finiteSquareZeroMap {r s : ℕ} (f : (Fin r → 𝕜) →ₗ[𝕜] (Fin s → 𝕜)) :
    finiteSquareZero.{u} 𝕜 r ⟶ finiteSquareZero.{u} 𝕜 s := by
  let g : (finiteSquareZero.{u} 𝕜 r).carrier ⟶ (finiteSquareZero.{u} 𝕜 s).carrier :=
    (CommAlgCat.uliftFunctor 𝕜).map (CommAlgCat.ofHom (TrivSqZeroExt.map f))
  refine homMk g.hom ?_
  apply AlgHom.ext
  intro z
  exact TrivSqZeroExt.fst_map f z.down

/-- The algebra map of `finiteSquareZeroMap 𝕜 f` sends `z` to
`ULift.up (TrivSqZeroExt.map f z.down)`. -/
@[simp]
theorem finiteSquareZeroMap_apply {r s : ℕ}
    (f : (Fin r → 𝕜) →ₗ[𝕜] (Fin s → 𝕜)) (z : (finiteSquareZero.{u} 𝕜 r).carrier) :
    ((forgetToCommAlgCat.map (finiteSquareZeroMap 𝕜 f)).hom z).down =
      TrivSqZeroExt.map f z.down := rfl

/-- `finiteSquareZeroMap 𝕜 LinearMap.id = 𝟙 (finiteSquareZero 𝕜 r)`. -/
@[simp]
theorem finiteSquareZeroMap_id (r : ℕ) :
    finiteSquareZeroMap.{u} 𝕜 (LinearMap.id : (Fin r → 𝕜) →ₗ[𝕜] (Fin r → 𝕜)) =
      𝟙 (finiteSquareZero 𝕜 r) := by
  apply hom_ext
  apply AlgHom.ext
  intro z
  apply ULift.ext
  change TrivSqZeroExt.map LinearMap.id z.down = z.down
  rw [TrivSqZeroExt.map_id]
  rfl

/-- `finiteSquareZeroMap 𝕜 (g ∘ₗ f) = finiteSquareZeroMap 𝕜 f ≫ finiteSquareZeroMap 𝕜 g`. -/
theorem finiteSquareZeroMap_comp {r s t : ℕ}
    (f : (Fin r → 𝕜) →ₗ[𝕜] (Fin s → 𝕜)) (g : (Fin s → 𝕜) →ₗ[𝕜] (Fin t → 𝕜)) :
    finiteSquareZeroMap.{u} 𝕜 (g.comp f) =
      finiteSquareZeroMap 𝕜 f ≫ finiteSquareZeroMap 𝕜 g := by
  apply hom_ext
  apply AlgHom.ext
  intro z
  apply ULift.ext
  change TrivSqZeroExt.map (g.comp f) z.down =
    TrivSqZeroExt.map g (TrivSqZeroExt.map f z.down)
  rw [TrivSqZeroExt.map_comp_map]
  rfl

/-- The algebra equivalence
`ULift.{u} (TrivSqZeroExt 𝕜 (Fin 0 → 𝕜)) ≃ₐ[𝕜] ULift.{u} 𝕜` from the carrier of
`finiteSquareZero 𝕜 0` to that of `trivialScalar 𝕜`: it sends `z` to `ULift.up z.down.fst`, and
its inverse sends `x` to `ULift.up (TrivSqZeroExt.inl x.down)`. -/
def finiteSquareZeroZeroAlgEquiv :
    (finiteSquareZero.{u} 𝕜 0).carrier ≃ₐ[𝕜] (trivialScalar.{u} 𝕜).carrier :=
  let e : TrivSqZeroExt 𝕜 (Fin 0 → 𝕜) ≃ₐ[𝕜] 𝕜 :=
    AlgEquiv.ofAlgHom (TrivSqZeroExt.fstHom 𝕜 𝕜 (Fin 0 → 𝕜))
      (TrivSqZeroExt.inlAlgHom 𝕜 𝕜 (Fin 0 → 𝕜))
      (by
        apply AlgHom.ext
        intro a
        rfl)
      (by
        apply AlgHom.ext
        intro z
        apply TrivSqZeroExt.ext
        · rfl
        · funext i
          exact Fin.elim0 i)
  ULift.algEquiv.trans (e.trans ULift.algEquiv.symm)

/-- `(finiteSquareZeroZeroAlgEquiv 𝕜 z).down = z.down.fst`. -/
@[simp]
theorem finiteSquareZeroZeroAlgEquiv_apply (z : (finiteSquareZero.{u} 𝕜 0).carrier) :
    (finiteSquareZeroZeroAlgEquiv 𝕜 z).down = z.down.fst := rfl

/-- `((finiteSquareZeroZeroAlgEquiv 𝕜).symm x).down = TrivSqZeroExt.inl x.down`. -/
@[simp]
theorem finiteSquareZeroZeroAlgEquiv_symm_apply (x : (trivialScalar.{u} 𝕜).carrier) :
    ((finiteSquareZeroZeroAlgEquiv 𝕜).symm x).down = TrivSqZeroExt.inl x.down := rfl

/-- The isomorphism `finiteSquareZero 𝕜 0 ≅ trivialScalar 𝕜` with forward algebra map
`finiteSquareZeroZeroAlgEquiv 𝕜` and inverse algebra map `(finiteSquareZeroZeroAlgEquiv 𝕜).symm`.
-/
def finiteSquareZeroZeroIso : finiteSquareZero.{u} 𝕜 0 ≅ trivialScalar.{u} 𝕜 :=
  isoMk (finiteSquareZeroZeroAlgEquiv 𝕜) (by
    apply AlgHom.ext
    intro z
    rfl)

/-- The algebra equivalence from the carrier `ULift.{u} (TrivSqZeroExt 𝕜 (Fin 1 → 𝕜))` of
`finiteSquareZero 𝕜 1` to `DualNumber 𝕜`, in the universe of `𝕜`: it sends `z` to the dual
number with `fst = z.down.fst` and `snd = z.down.snd 0`, and its inverse sends `x` to
`ULift.up (x.fst, fun _ ↦ x.snd)`. -/
def finiteSquareZeroOneAlgEquivDualNumber :
    (finiteSquareZero.{u} 𝕜 1).carrier ≃ₐ[𝕜] DualNumber 𝕜 :=
  let e : (Fin 1 → 𝕜) ≃ₗ[𝕜] 𝕜 := LinearEquiv.funUnique (Fin 1) 𝕜 𝕜
  let e' : TrivSqZeroExt 𝕜 (Fin 1 → 𝕜) ≃ₐ[𝕜] DualNumber 𝕜 :=
    AlgEquiv.ofAlgHom (TrivSqZeroExt.map e.toLinearMap)
      (TrivSqZeroExt.map e.symm.toLinearMap)
      (by
        rw [← TrivSqZeroExt.map_comp_map]
        have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
          apply LinearMap.ext
          intro x
          exact e.apply_symm_apply x
        rw [he, TrivSqZeroExt.map_id])
      (by
        rw [← TrivSqZeroExt.map_comp_map]
        have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
          apply LinearMap.ext
          intro x
          exact e.symm_apply_apply x
        rw [he, TrivSqZeroExt.map_id])
  ULift.algEquiv.trans e'

/-- The equivalence with dual numbers preserves augmentations:
`(finiteSquareZeroOneAlgEquivDualNumber 𝕜 z).fst = (finiteSquareZero 𝕜 1).augmentation z`. -/
@[simp]
theorem finiteSquareZeroOneAlgEquivDualNumber_augmentation
    (z : (finiteSquareZero.{u} 𝕜 1).carrier) :
    (finiteSquareZeroOneAlgEquivDualNumber 𝕜 z).fst =
      (finiteSquareZero 𝕜 1).augmentation z := by
  change (TrivSqZeroExt.map (LinearEquiv.funUnique (Fin 1) 𝕜 𝕜).toLinearMap z.down).fst =
    z.down.fst
  exact TrivSqZeroExt.fst_map _ _

/-- `(finiteSquareZeroOneAlgEquivDualNumber 𝕜 z).snd = z.down.snd 0`. -/
@[simp]
theorem finiteSquareZeroOneAlgEquivDualNumber_snd (z : (finiteSquareZero.{u} 𝕜 1).carrier) :
    (finiteSquareZeroOneAlgEquivDualNumber 𝕜 z).snd = z.down.snd 0 := by
  change (TrivSqZeroExt.map (LinearEquiv.funUnique (Fin 1) 𝕜 𝕜).toLinearMap z.down).snd =
    z.down.snd 0
  rw [TrivSqZeroExt.snd_map]
  rfl

/-- The inverse equivalence preserves augmentations:
`(finiteSquareZero 𝕜 1).augmentation ((finiteSquareZeroOneAlgEquivDualNumber 𝕜).symm x) =
x.fst`. -/
@[simp]
theorem finiteSquareZeroOneAlgEquivDualNumber_symm_augmentation (x : DualNumber 𝕜) :
    (finiteSquareZero.{u} 𝕜 1).augmentation
        ((finiteSquareZeroOneAlgEquivDualNumber 𝕜).symm x) = x.fst := by
  change (TrivSqZeroExt.map (LinearEquiv.funUnique (Fin 1) 𝕜 𝕜).symm.toLinearMap x).fst = x.fst
  exact TrivSqZeroExt.fst_map _ _

/-- The inverse equivalence repeats the dual coordinate:
`((finiteSquareZeroOneAlgEquivDualNumber 𝕜).symm x).down.snd i = x.snd`. -/
@[simp]
theorem finiteSquareZeroOneAlgEquivDualNumber_symm_snd (x : DualNumber 𝕜) (i : Fin 1) :
    ((finiteSquareZeroOneAlgEquivDualNumber.{u} 𝕜).symm x).down.snd i = x.snd := by
  change (TrivSqZeroExt.map (LinearEquiv.funUnique (Fin 1) 𝕜 𝕜).symm.toLinearMap x).snd i =
    x.snd
  rw [TrivSqZeroExt.snd_map]
  rfl

end AugmentedWeilAlgebra
