/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.GluedBundleHom
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePointIdealSections

@[expose] public noncomputable section

/-!
# The ideal sheaf of a point as a glued line bundle

Let `U` and `V` cover an integral scheme, with `x ∈ U \ V`, and let `t` be a nonzero function on `U`
that generates the maximal ideal at `x` and is invertible at every other point of `U`. Then the line
bundle glued from `U` and `V` with inverse gluing matrix `t⁻¹` is isomorphic to the ideal sheaf
`O(-x)` of the point.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} [IsIntegral X] {U : X.Opens} {x : X} (hxU : x ∈ U) (t : Γ(X, U))

-- The function `t` as a rational function.
def ratFun : X.functionField := @Scheme.germToFunctionField _ _ U ⟨⟨x, hxU⟩⟩ t

-- A section on a chart is regular there as a rational function.
theorem isRegularOn_ratFun : IsRegularOn U (ratFun hxU t) := fun hU ↦
  ⟨t, by rw [show hU = ⟨⟨x, hxU⟩⟩ from Subsingleton.elim _ _]; rfl⟩

-- The inverse of `t` is regular where `t` is invertible.
theorem isRegularOn_ratFun_inv : IsRegularOn (X.basicOpen t) (ratFun hxU t)⁻¹ := by
  intro hW
  have hu : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le t)).op t) :=
    X.toRingedSpace.isUnit_res_basicOpen t
  refine ⟨↑hu.unit⁻¹, ?_⟩
  have h1 : @Scheme.germToFunctionField _ _ _ hW (X.presheaf.map (homOfLE
    (X.basicOpen_le t)).op t) =
      ratFun hxU t := by
    have := @germToFunctionField_map _ _ _ _ hW (X.basicOpen_le t) t
    exact this
  rw [← h1]
  exact map_units_inv (ConcreteCategory.hom (X.germToFunctionField (X.basicOpen t))) hu.unit

private theorem stalkSpecializes_injective (y : X) :
    Function.Injective (X.presheaf.stalkSpecializes (genericPoint_specializes y)) :=
  IsFractionRing.injective (X.presheaf.stalk y) X.functionField

variable {t}

-- A local parameter generating a nonzero maximal ideal is not zero as a rational function.
theorem ratFun_ne_zero (hspan : Ideal.span {X.presheaf.germ U x hxU t} =
    IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (hm : IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≠ ⊥) : ratFun hxU t ≠ 0 := by
  intro h0
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  rw [ratFun, ← X.algebraMap_germ_eq_germToFunctionField hxU] at h0
  have : X.presheaf.germ U x hxU t = 0 :=
    stalkSpecializes_injective x (h0.trans (map_zero _).symm)
  rw [this, Ideal.span_singleton_eq_bot.mpr rfl] at hspan
  exact hm hspan.symm

-- A function `a` with `t⁻¹ a` regular near `x` vanishes at `x`.
theorem mem_maximalIdeal_of_isRegularOn
    (hspan : Ideal.span {X.presheaf.germ U x hxU t} = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (ht0 : ratFun hxU t ≠ 0) {O : X.Opens} (hO : Nonempty O) (hxO : x ∈ O) (a : Γ(X, O))
    (hreg : IsRegularOn (O ⊓ U) ((ratFun hxU t)⁻¹ * @Scheme.germToFunctionField _ _ O hO a)) :
    X.presheaf.germ O x hxO a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  have hne : Nonempty (O ⊓ U : X.Opens) := ⟨⟨x, hxO, hxU⟩⟩
  obtain ⟨b, hb⟩ := hreg hne
  have e : @Scheme.germToFunctionField _ _ O hO a = ratFun hxU t *
      @Scheme.germToFunctionField _ _ _ hne b := by
    rw [hb, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  rw [← X.algebraMap_germ_eq_germToFunctionField hxO, ratFun,
    ← X.algebraMap_germ_eq_germToFunctionField hxU,
    ← X.algebraMap_germ_eq_germToFunctionField (U := O ⊓ U) ⟨hxO, hxU⟩, ← map_mul] at e
  have e' := stalkSpecializes_injective x e
  rw [e', ← hspan]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

-- A function vanishing at `x` becomes regular on `U` after division by `t`.
theorem isRegularOn_of_mem_maximalIdeal (hunit : ∀ y ∈ U, y ≠ x → y ∈ X.basicOpen t)
    (hspan : Ideal.span {X.presheaf.germ U x hxU t} = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (ht0 : ratFun hxU t ≠ 0) {O : X.Opens} (hO : Nonempty O) (a : Γ(X, O))
    (ha : ∀ hxO : x ∈ O, X.presheaf.germ O x hxO a ∈ IsLocalRing.maximalIdeal
      (X.presheaf.stalk x)) :
    IsRegularOn (O ⊓ U) ((ratFun hxU t)⁻¹ * @Scheme.germToFunctionField _ _ O hO a) := by
  refine IsRegularOn.of_locally fun y hy ↦ ?_
  by_cases hyx : y = x
  · subst hyx
    have hm := ha hy.1
    rw [← hspan] at hm
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hm
    obtain ⟨W, hyW, b, hb⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf c
    refine ⟨W ⊓ (O ⊓ U), inf_le_right, ⟨hyW, hy⟩, fun hW' ↦ ⟨X.presheaf.map
      (homOfLE (inf_le_left : W ⊓ (O ⊓ U) ≤ W)).op b, ?_⟩⟩
    have : Nonempty U := ⟨⟨y, hy.2⟩⟩
    have hWne : Nonempty W := ⟨⟨y, hyW⟩⟩
    rw [@germToFunctionField_map _ _ _ _ hW' inf_le_left b,
      ← X.algebraMap_germ_eq_germToFunctionField hyW, hb,
      ← X.algebraMap_germ_eq_germToFunctionField (U := O) hy.1, ← hc, map_mul,
      X.algebraMap_germ_eq_germToFunctionField hy.2,
      ← show ratFun hxU t = X.germToFunctionField U t from rfl,
      mul_comm _ (ratFun hxU t), ← mul_assoc, inv_mul_cancel₀ ht0,
      one_mul]
  · refine ⟨O ⊓ X.basicOpen t, inf_le_inf_left O (X.basicOpen_le t), ⟨hy.1, hunit y hy.2 hyx⟩, ?_⟩
    exact ((isRegularOn_ratFun_inv hxU t).mono inf_le_right).mul
      (isRegularOn_germ hO inf_le_left a)

variable (t) in
-- The inverse gluing matrix `t⁻¹` of the ideal sheaf of `x`.
def pointMat : Matrix (Fin 1) (Fin 1) X.functionField := !![(ratFun hxU t)⁻¹]

variable (t) in
-- Its inverse `t`.
def pointMatInv : Matrix (Fin 1) (Fin 1) X.functionField := !![ratFun hxU t]

-- Action of the point matrix on rational coordinates.
private theorem pointMat_mulVec (z : Fin 1 → X.functionField) :
    (pointMat hxU t).mulVec z = fun _ ↦ (ratFun hxU t)⁻¹ * z 0 := by
  funext i
  simp [pointMat, Matrix.mulVec, dotProduct]

variable {V : X.Opens} (hunit : ∀ y ∈ U, y ≠ x → y ∈ X.basicOpen t)
  (hspan : Ideal.span {X.presheaf.germ U x hxU t} = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
  (ht0 : ratFun hxU t ≠ 0)

-- Sections of the structure module as functions.
def unitSec {O : X.Opens} : Γ(CoherentCurveLinearSeries.structureModule X, O) → Γ(X, O) :=
  fun s ↦ s

omit [_root_.AlgebraicGeometry.IsIntegral X] in
-- The section of the unit module preserves addition.
private theorem unitSec_add {O : X.Opens}
    (s s' : Γ(CoherentCurveLinearSeries.structureModule X, O)) :
    unitSec (s + s') = unitSec s + unitSec s' := rfl

omit [_root_.AlgebraicGeometry.IsIntegral X] in
-- The section of the unit module commutes with scalar multiplication.
private theorem unitSec_smul {O : X.Opens} (a : Γ(X, O))
    (s : Γ(CoherentCurveLinearSeries.structureModule X, O)) : unitSec (a • s) = a * unitSec s := rfl

include hunit hspan ht0 in
-- The tuples of the sections of `O(-x)`.
def pointTupleMap : TupleMap U V (pointMat hxU t) (pointIdeal x) where
  T O hO m := fun _ ↦ @Scheme.germToFunctionField _ _ O hO (unitSec ((pointIdealι x).app O m))
  add O hO m m' := by
    funext i
    rw [map_add, unitSec_add, map_add, Pi.add_apply]
  smul O hO a m := by
    funext i
    rw [Scheme.Modules.Hom.app_smul, unitSec_smul, map_mul]
    rfl
  res O O' hO hO' hle m := by
    funext i
    have h := ConcreteCategory.congr_hom ((pointIdealι x).mapPresheaf.naturality (homOfLE hle).op) m
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h
    change @Scheme.germToFunctionField _ _ O' hO' (unitSec ((pointIdealι x).app O' _)) = _
    erw [h]
    exact @germToFunctionField_map _ _ _ _ hO' hle _
  pred O hO m := by
    refine ⟨fun _ ↦ isRegularOn_germ hO inf_le_left _, ?_⟩
    rw [pointMat_mulVec]
    refine fun _ ↦ isRegularOn_of_mem_maximalIdeal hxU hunit hspan ht0 hO _ fun hxO ↦ ?_
    refine (evalResidue_app_eq_zero_iff hxO (unitSec ((pointIdealι x).app O m))).mp ?_
    have h := congrArg (fun φ ↦ φ.app O m) (kernel.condition (evalResidue x))
    simp only [Scheme.Modules.Hom.comp_app] at h
    exact h.trans rfl

include ht0 in
-- The specified inverse point matrix is a left inverse.
theorem pointMatInv_mul_pointMat : pointMatInv hxU t * pointMat hxU t = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [pointMat, pointMatInv, ht0]

-- The point matrix `pointMatInv` is regular on all of `U`.
theorem isRegularOn_pointMatInv (k : Fin 1) : IsRegularOn U (pointMatInv hxU t 0 k) := by
  simpa [pointMatInv] using isRegularOn_ratFun hxU t

variable (hUV : U ⊔ V = ⊤)

include hspan hUV in
-- The inclusion of the glued line bundle in the structure sheaf vanishes at `x`.
theorem gluedCoord_comp_evalResidue :
    gluedCoord hUV (pointMatInv_mul_pointMat hxU ht0) 0 (isRegularOn_pointMatInv hxU) ≫
      evalResidue x = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun O ↦ ?_
  ext s
  by_cases hxO : x ∈ O
  · have hO : Nonempty O := ⟨⟨x, hxO⟩⟩
    set a := unitSec ((gluedCoord hUV (pointMatInv_mul_pointMat hxU ht0) 0
      (isRegularOn_pointMatInv hxU)).app O s)
    have ha : @Scheme.germToFunctionField _ _ O hO a = ratTuple O hO (gluedIncl _ _ _ O s) 0 :=
      germ_gluedCoord_app hUV _ 0 _ O hO s
    have hreg : IsRegularOn (O ⊓ U)
      ((ratFun hxU t)⁻¹ * @Scheme.germToFunctionField _ _ O hO a) := by
      have := (s.2 hO).2 0
      rw [pointMat_mulVec] at this
      rw [ha]
      exact this
    exact (evalResidue_app_eq_zero_iff hxO a).mpr
      (mem_maximalIdeal_of_isRegularOn hxU hspan ht0 hO hxO a hreg)
  · have := subsingleton_residueSkyscraper (x := x) hxO
    exact Subsingleton.elim _ _

-- The inclusion of the glued line bundle in `O(-x)`.
def gluedToPoint : gluedSheaf U V (pointMat hxU t) ⟶ pointIdeal x :=
  kernel.lift (evalResidue x)
    (gluedCoord hUV (pointMatInv_mul_pointMat hxU ht0) 0 (isRegularOn_pointMatInv hxU))
    (gluedCoord_comp_evalResidue hxU hspan ht0 hUV)

-- The map to the point ideal agrees with its defining inclusion.
private theorem gluedToPoint_ι : gluedToPoint hxU hspan ht0 hUV ≫ pointIdealι x =
    gluedCoord hUV (pointMatInv_mul_pointMat hxU ht0) 0 (isRegularOn_pointMatInv hxU) :=
  kernel.lift_ι _ _ _

-- **The ideal sheaf of a point as a glued line bundle.** Let `U` and `V` cover an integral scheme,
-- `x ∈ U`, and let `t` be a function on `U`, nonzero as a rational function, that generates the
-- maximal ideal at `x` and is invertible at every other point of `U`. The glued sheaf with inverse
-- gluing matrix `t⁻¹` is isomorphic to the ideal sheaf `O(-x)`.
def pointGluedIso : gluedSheaf U V (pointMat hxU t) ≅ pointIdeal x where
  hom := gluedToPoint hxU hspan ht0 hUV
  inv := (pointTupleMap hxU hunit hspan ht0 (V := V)).hom
  hom_inv_id := by
    refine glued_hom_ext fun O hO s ↦ ?_
    rw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, TupleMap.ratTuple_hom_app]
    funext i
    fin_cases i
    have e := congrArg (fun φ ↦ φ.app O s) (gluedToPoint_ι hxU hspan ht0 hUV)
    simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply] at e
    change @Scheme.germToFunctionField _ _ O hO (unitSec ((pointIdealι x).app O
      ((gluedToPoint hxU hspan ht0 hUV).app O s))) = _
    rw [e]
    exact germ_gluedCoord_app hUV _ 0 _ O hO s
  inv_hom_id := by
    rw [← cancel_mono (pointIdealι x), Category.assoc, gluedToPoint_ι, Category.id_comp]
    refine unit_hom_ext fun O hO m ↦ ?_
    change @Scheme.germToFunctionField _ _ O hO ((gluedCoord hUV
      (pointMatInv_mul_pointMat hxU ht0) 0
      (isRegularOn_pointMatInv hxU)).app O ((pointTupleMap hxU hunit hspan ht0).hom.app O m)) = _
    rw [germ_gluedCoord_app, TupleMap.ratTuple_hom_app]
    rfl

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
