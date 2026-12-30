/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGRelativeCYCospanGluing
public import MathlibExt.CategoryTheory.DGModuleConeShiftModelsShiftedModuleMap

/-!
# Coefficients of relative cyclic classes

Evaluate a cone class on the shifted scalar generator. The differential of its
interior cancels the trace term in the chosen naturality homotopy, leaving the
negative of the transferred boundary. Projecting a cone boundary along a chain
map also gives a closed coefficient for the individual categories of a cospan.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CochainComplex CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.CategoryTheory.DGRelativeCYCospanGluing
open MathlibExt.CategoryTheory.DGCalabiYauMapModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

namespace MathlibExt.CategoryTheory.DGRelativeCYBoundaryCoefficients

universe u
variable {k : Type u} [Field k] {n : ℤ}

set_option backward.isDefEq.respectTransparency false

private def generator (k : Type u) [Field k] (n : ℤ) : ((𝟙_ (Cochains k))⟦n⟧).X (-n) :=
  ((𝟙_ (Cochains k)).shiftFunctorObjXIso n (-n) 0 (by omega)).inv (1 : k)

private theorem scalar_generator (v : ((𝟙_ (Cochains k))⟦n⟧).X (-n)) :
    shiftedUnitScalar k n v • generator k n = v := by
  let e := (𝟙_ (Cochains k)).shiftFunctorObjXIso n (-n) 0 (by omega)
  change shiftedUnitScalar k n v • e.inv (1 : k) = v
  rw [← map_smul]
  have h : shiftedUnitScalar k n v • (1 : k) = shiftedUnitScalar k n v := mul_one _
  rw [h]
  exact ConcreteCategory.congr_hom e.hom_inv_id v

variable {K L : Cochains k} {g : K ⟶ L}

private theorem cone_cycle (a : (𝟙_ (Cochains k))⟦n⟧ ⟶ mappingCone g)
    (v : ((𝟙_ (Cochains k))⟦n⟧).X (-n)) :
    (mappingCone g).d (-n) (1 - n) (a.f (-n) v) = 0 := by
  rw [← ModuleCat.comp_apply, a.comm, shiftFunctor_obj_d']
  have h : (𝟙_ (Cochains k)).d (-n + n) (1 - n + n) = 0 := rfl
  rw [h, smul_zero, zero_comp]
  rfl

private theorem boundary_cycle (a : (𝟙_ (Cochains k))⟦n⟧ ⟶ mappingCone g)
    (v : ((𝟙_ (Cochains k))⟦n⟧).X (-n)) :
    K.d (1 - n) (1 - n + 1) ((mappingCone.fst g).val.v (-n) (1 - n) (by omega)
      (a.f (-n) v)) = 0 := by
  have h := mappingCone.d_fst_v g (-n) (1 - n) (1 - n + 1) (by omega) rfl
  have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (a.f (-n) v)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg,
    LinearMap.neg_apply] at e
  rw [show ((mappingCone g).d (-n) (1 - n)).hom (a.f (-n) v) = 0 from cone_cycle a v,
    map_zero] at e
  exact neg_eq_zero.mp e.symm

/-- Over a field, project the first component of a cone class from the unit
shifted by `n` along any chain map to the chosen negative complex of `D`.
The evaluation on the generator gives the normalized closed map into the
specified shift by `1 - n`. -/
def projectedBoundary {S : NegativeTraceSystem k} {A : DGCat k}
    (D : CYCategoryData S A)
    (shift : CofibrantShiftModel (⟨D.bar.module, D.bar.cofibrant⟩) (1 - n))
    (a : (𝟙_ (Cochains k))⟦n⟧ ⟶ mappingCone g) (p : K ⟶ (S.negative A).complex) :
    BoundaryModuleMap D n shift (fun v => p.f (1 - n)
      ((mappingCone.fst g).val.v (-n) (1 - n) (by omega) (a.f (-n) v))) := by
  let E := p ≫ D.projection.map ≫ D.evaluation.comparison
  let b := (mappingCone.fst g).val.v (-n) (1 - n) (by omega) (a.f (-n) (generator k n))
  have closed : dgDifferential k (1 - n) (E.f (1 - n) b) = 0 := by
    change (dgHomComplex k _ _).d _ _ (E.f (1 - n) b) = 0
    rw [← ModuleCat.comp_apply, E.comm, ModuleCat.comp_apply, show K.d _ _ b = 0 from
      boundary_cycle a (generator k n), map_zero]
  refine ⟨_, closed, ?_, shifted_dg_module_map k _ _ _ _ _ closed _⟩
  intro v
  conv_lhs => rw [← scalar_generator v]
  simp only [map_smul]
  rfl

variable {A B : DGCat k} {S : NegativeTraceSystem k} {f : A ⟶ B}
    {DA : CYCategoryData S A} {DB : CYCategoryData S B}

private theorem cast_fst (i j : ℤ) (h : i + 1 = j) (w : (mappingCone g).X i) :
    degreeCast K h ((mappingCone.fst g).val.v i (i + 1) rfl w) =
      (mappingCone.fst g).val.v i j h w := by
  subst j
  rfl

private theorem relative_cycle (a : RelativeNegativeClass S f n)
    (v : ((𝟙_ (Cochains k))⟦n⟧).X (-n)) :
    (S.negative A).complex.d (1 - n) (1 - n + 1) (relativeBoundaryValue a v) = 0 := by
  rw [relativeBoundaryValue, cast_fst]
  exact boundary_cycle a v

private theorem interior_d (a : RelativeNegativeClass S f n)
    (v : ((𝟙_ (Cochains k))⟦n⟧).X (-n)) :
    (S.negative B).complex.d (-n) (1 - n) (relativeInteriorValue a v) =
      -(S.map f).map.f (1 - n) (relativeBoundaryValue a v) := by
  rw [relativeBoundaryValue, cast_fst, relativeInteriorValue]
  unfold RelativeNegativeClass relativeNegativeComplex at a
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (mappingCone.d_snd_v (S.map f).map (-n) (1 - n) (by omega))) (a.f (-n) v)
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [show ((mappingCone (S.map f).map).d (-n) (1 - n)).hom (a.f (-n) v) = 0 from
    cone_cycle a v, map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem homotopy_d {p q : K ⟶ L} {H : Cochain K L (-1)}
    (h : δ (-1) 0 H = Cochain.ofHom p - Cochain.ofHom q)
    (x : K.X (1 - n)) (hx : K.d (1 - n) (1 - n + 1) x = 0) :
    L.d (-n) (1 - n) (H.v (1 - n) (-n) (by omega) x) = p.f (1 - n) x - q.f (1 - n) x := by
  have e := δ_v (-1) 0 (by omega) H (1 - n) (1 - n) (by omega) (-n) (1 - n + 1)
    (by omega) rfl
  rw [h, Cochain.sub_v, Cochain.ofHom_v, Cochain.ofHom_v, Int.negOnePow_zero, one_smul] at e
  have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) x
  simp only [ModuleCat.hom_sub, ModuleCat.hom_add, LinearMap.add_apply, LinearMap.sub_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, show (K.d _ _).hom x = 0 from hx, map_zero,
    add_zero] at he
  exact he.symm

private theorem d_cast (i j : ℤ) (h : j = i + 1) (x : K.X i) (y : K.X j)
    (e : K.d i j x = -y) : K.d i (i + 1) x = -degreeCast K h y := by
  subst j
  exact e

private theorem corrected_d (F : RelativeCYContext S f DA DB) (a : RelativeNegativeClass S f n)
    (v : ((𝟙_ (Cochains k))⟦n⟧).X (-n)) :
    (dgHomComplex k DB.inverse.replacement.module DB.bar.module).d (-n) (1 - n)
      (DB.evaluation.comparison.f (-n) (DB.projection.map.f (-n) (relativeInteriorValue a v)) +
        F.naturality.v (1 - n) (-n) (by omega)
          (DA.projection.map.f (1 - n) (relativeBoundaryValue a v))) =
    -(phiTransfer F.induction F.counit F.dualBaseChange F.dualCounit).f (1 - n)
      (DA.evaluation.comparison.f (1 - n)
        (DA.projection.map.f (1 - n) (relativeBoundaryValue a v))) := by
  have hx : (S.mixed A).total.complex.d (1 - n) (1 - n + 1)
      (DA.projection.map.f (1 - n) (relativeBoundaryValue a v)) = 0 := by
    rw [← ModuleCat.comp_apply, DA.projection.map.comm, ModuleCat.comp_apply, relative_cycle,
      map_zero]
  rw [map_add, homotopy_d F.naturality_boundary _ hx, ← ModuleCat.comp_apply,
    DB.evaluation.comparison.comm, ModuleCat.comp_apply,
    ← ModuleCat.comp_apply (DB.projection.map.f (-n)) ((S.mixed B).total.complex.d _ _),
    DB.projection.map.comm, ModuleCat.comp_apply, interior_d, map_neg, map_neg]
  have hp := ConcreteCategory.congr_hom (congrArg (fun u => HomologicalComplex.Hom.f u (1 - n))
    F.projection_comm) (relativeBoundaryValue a v)
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hp ⊢
  rw [hp]
  abel

/-- For a relative negative class of any integral shift `n` over a field, the
chosen relative CY context gives a closed degree `1 - n` boundary and a degree
`-n` primitive corrected by its naturality cochain. Both are normalized on
every scalar, and the differential of the primitive is the negative transfer. -/
theorem exists_coefficients (F : RelativeCYContext S f DA DB) (a : RelativeNegativeClass S f n) :
    ∃ (b : DGHom k (1 - n) DA.inverse.replacement.module DA.bar.module)
      (h : DGHom k (-n) DB.inverse.replacement.module DB.bar.module),
      dgDifferential k (1 - n) b = 0 ∧
      (∀ v : ((𝟙_ (Cochains k))⟦n⟧).X (-n),
        DA.evaluation.comparison.f (1 - n) (DA.projection.map.f (1 - n)
          (relativeBoundaryValue a v)) = shiftedUnitScalar k n v • b) ∧
      (∀ v : ((𝟙_ (Cochains k))⟦n⟧).X (-n),
        DB.evaluation.comparison.f (-n) (DB.projection.map.f (-n) (relativeInteriorValue a v)) +
          F.naturality.v (1 - n) (-n) (by omega)
            (DA.projection.map.f (1 - n) (relativeBoundaryValue a v)) =
          shiftedUnitScalar k n v • h) ∧
      dgDifferential k (-n) h =
        -degreeCast (dgHomComplex k DB.inverse.replacement.module DB.bar.module) (by omega)
          ((phiTransfer F.induction F.counit F.dualBaseChange F.dualCounit).f (1 - n) b) := by
  let v := generator k n
  let x := DA.projection.map.f (1 - n) (relativeBoundaryValue a v)
  let b := DA.evaluation.comparison.f (1 - n) x
  let h := DB.evaluation.comparison.f (-n) (DB.projection.map.f (-n) (relativeInteriorValue a v)) +
    F.naturality.v (1 - n) (-n) (by omega) x
  refine ⟨b, h, ?_, ?_, ?_, d_cast _ _ _ _ _ (corrected_d F a v)⟩
  · change (dgHomComplex k _ _).d _ _ (DA.evaluation.comparison.f _ x) = 0
    rw [← ModuleCat.comp_apply, DA.evaluation.comparison.comm, ModuleCat.comp_apply]
    unfold x
    rw [← ModuleCat.comp_apply (DA.projection.map.f _) ((S.mixed A).total.complex.d _ _),
      DA.projection.map.comm, ModuleCat.comp_apply, relative_cycle,
      map_zero, map_zero]
  · intro u
    conv_lhs => rw [← scalar_generator u]
    simp only [relativeBoundaryValue, map_smul]
    rfl
  · intro u
    conv_lhs => rw [← scalar_generator u]
    simp only [relativeInteriorValue, relativeBoundaryValue, map_smul, ← smul_add]
    rfl

end MathlibExt.CategoryTheory.DGRelativeCYBoundaryCoefficients
