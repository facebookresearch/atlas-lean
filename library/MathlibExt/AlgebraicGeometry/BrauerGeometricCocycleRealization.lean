/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BrauerEvaluation
import MathlibExt.AlgebraicGeometry.BrauerZeroCycles
import MathlibExt.AlgebraicGeometry.FiniteGaloisCocycleDescent
import MathlibExt.AlgebraicGeometry.GaloisCechProductUnits
import MathlibExt.AlgebraicGeometry.RepresentedFreeCechExact

/-!
# Geometric realization of a homogeneous Brauer cocycle

On one finite Galois chart take the unit whose coordinates are the descended
values at triples starting with the identity. Evaluation detects the vanishing
of its alternating coboundary before passing to the associated sheaf.
-/

noncomputable section

namespace AlgebraicGeometry.BrauerEvaluation

open CategoryTheory CategoryTheory.Limits Opposite BrauerCoefficients AlgebraicTopology
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] (P : GaloisCechChart K)

private abbrev dropFace (i : Fin 4) : cechTerm P 3 ⟶ cechTerm P 2 :=
  (galoisCover P).cechNerve.δ i

private lemma point_face (i : Fin 4) (g : Fin 4 → Field.absoluteGaloisGroup K) :
    cechGeometricPoint P 3 g ≫ dropFace P i =
      cechGeometricPoint P 2 (fun j => g (i.succAbove j)) := by
  apply WidePullback.hom_ext
  · intro j
    simp [cechGeometricPoint, dropFace, SimplicialObject.δ, Arrow.cechNerve,
      SimplexCategory.δ, SimplexCategory.mkHom]
  · simp [cechGeometricPoint, dropFace, SimplicialObject.δ, Arrow.cechNerve]

private def atPoint {T : Scheme.{0}} (p : Spec (.of (SeparableClosure K)) ⟶ T) :
    unitsPresheaf.obj (op T) →+ SepUnits K :=
  (Units.map ((Scheme.ΓSpecIso _).hom.hom.comp (Scheme.Γ.map p.op).hom)).toAdditive

/-- The restriction formula on units follows from `Functor.map_comp` for global sections. -/
private lemma atPoint_map {X Y : Scheme.{0}} (p : Spec (.of (SeparableClosure K)) ⟶ X)
    (q : X ⟶ Y) (s : unitsPresheaf.obj (op Y)) :
    atPoint p (unitsPresheaf.map q.op s) = unitPointValue (p ≫ q) s := by
  unfold unitPointValue
  rw [op_comp, Functor.map_comp]
  rfl

variable (c : TwoCocycles K) (s : unitsPresheaf.obj (op (cechTerm P 2)))

/-- The four terms of `TopRep.homogeneousCochains.d_apply` at a two-cocycle
cancel by `HomologicalComplex.iCycles_d`. -/
private lemma onFour (g h i j : Field.absoluteGaloisGroup K) :
    let z := ((TopRep.homogeneousCochains (unitsRep K)).iCycles 2 c).val
    z h i j - z g i j + z g h j - z g h i = 0 := by
  let C := TopRep.homogeneousCochains (unitsRep K)
  have h0 : (C.d 2 3).hom (C.iCycles 2 c) = 0 := by
    change (C.iCycles 2 ≫ C.d 2 3) c = 0
    rw [HomologicalComplex.iCycles_d]
    rfl
  dsimp only [C] at h0
  have he := congrArg (fun x : (TopRep.homogeneousCochains (unitsRep K)).X 3 =>
    x.val g h i j) h0
  dsimp only at he
  rw [TopRep.homogeneousCochains.d_apply] at he
  let z := (C.iCycles 2 c).val
  change z h i j - (z g i j - (z g h j - z g h i)) = (0 : SepUnits K) at he
  change z h i j - z g i j + z g h j - z g h i = (0 : SepUnits K)
  rw [← he]
  abel

variable (hs : ∀ g h i : Field.absoluteGaloisGroup K,
  unitPointValue (cechGeometricPoint P 2 ![g, h, i]) s =
    ((TopRep.homogeneousCochains (unitsRep K)).iCycles 2 c).val g h i)

include hs in
private lemma section_cycle :
    (∑ i : Fin 4, (-1 : ℤ) ^ i.val • unitsPresheaf.map (dropFace P i).op s) = 0 := by
  apply cechUnits_ext P 3
  intro g
  let p := cechGeometricPoint P 3 g
  change atPoint p _ = atPoint p 0
  have he (i : Fin 4) :
      atPoint p (unitsPresheaf.map (dropFace P i).op s) =
        ((TopRep.homogeneousCochains (unitsRep K)).iCycles 2 c).val
          (g (i.succAbove 0)) (g (i.succAbove 1)) (g (i.succAbove 2)) := by
    rw [atPoint_map, point_face]
    convert hs (g (i.succAbove 0)) (g (i.succAbove 1)) (g (i.succAbove 2)) using 3
    funext j
    fin_cases j <;> rfl
  rw [map_sum, map_zero]
  simp only [map_zsmul, he, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Fin.val_zero, Fin.val_succ]
  norm_num
  simpa only [sub_eq_add_neg, add_assoc] using! onFour c (g 0) (g 1) (g 2) (g 3)

private def toSection (T : Scheme.{0}) : unitsPresheaf.obj (op T) →+ gmSheaf.obj.obj (op T) :=
  ((toSheafify Scheme.etaleTopology (unitsPresheaf ⋙ AddCommGrpCat.uliftFunctor.{1})).app
    (op T)).hom.comp AddEquiv.ulift.symm.toAddMonoidHom

include hs in
private lemma boundary_zero :
    (geometricCechComplex P).d (-3) (-2) ≫ (cechDegreeTwoIso P).hom ≫
      unitSectionMap (cechTerm P 2) s = 0 := by
  unfold geometricCechComplex cechDegreeTwoIso
  rw [HomologicalComplex.extend_d_eq _ ComplexShape.embeddingDownNat
    (i := 3) (j := 2) (i' := -3) (j' := -2) rfl rfl,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  suffices ((alternatingFaceMapComplex EtaleAb).obj (augmentedFreeCech P).left).d 3 2 ≫
      unitSectionMap (cechTerm P 2) s = 0 by rw [this, comp_zero]
  rw [alternatingFaceMapComplex_obj_d _ 2, AlternatingFaceMapComplex.objD, Preadditive.sum_comp]
  apply (representedFreeEquiv (cechTerm P 3) gmSheaf).injective
  rw [map_sum, map_zero]
  have hz := congrArg (toSection (cechTerm P 3)) (section_cycle P c s hs)
  rw [map_sum, map_zero] at hz
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro i _
  rw [Preadditive.zsmul_comp, map_zsmul, map_zsmul]
  congr 1
  change representedFreeEquiv _ _ (representedFreeSheaf.map (dropFace P i) ≫
    unitSectionMap _ s) = _
  rw [representedFreeEquiv_map, representedFreeEquiv_unitSectionMap]
  let η := toSheafify Scheme.etaleTopology (unitsPresheaf ⋙ AddCommGrpCat.uliftFunctor.{1})
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (η.naturality (dropFace P i).op).symm) (ULift.up s)

include hs in
private def realize : GeometricCocycleRealization K c := by
  let z := (cechDegreeTwoIso P).hom ≫ unitSectionMap (cechTerm P 2) s
  have hz : ∀ i, (ComplexShape.up ℤ).Rel i (-2) → (geometricCechComplex P).d i (-2) ≫ z = 0 := by
    intro i hi
    change i + 1 = -2 at hi
    obtain rfl : i = -3 := by omega
    exact boundary_zero P c s hs
  exact {
    chart := P
    augmentation_quasiIso := geometricCechAugmentation_quasiIso P
    unitsSection := s
    cochain := HomologicalComplex.mkHomToSingle z hz
    cochain_component := by
      rw [HomologicalComplex.mkHomToSingle_f, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    point_values := hs }

end AlgebraicGeometry.BrauerEvaluation

namespace WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

open _root_.CategoryTheory _root_.AlgebraicGeometry
open BrauerCoefficients BrauerEvaluation BrauerInteroperability
open BrauerCorestriction BrauerLocalInvariant BrauerZeroCycles IntegerSchemeChow
open DiscreteGModules

/-- Every actual native two-cocycle has a finite Galois geometric Čech realization.
The same actual cover is used for its section, cochain and triple-point values. -/
public def source_geometric_cocycle_realization (K : Type) [Field K]
    (c : TwoCocycles K) : GeometricCocycleRealization K c := by
  let P := (finiteCocycleTable K c).choose
  let u := (finiteCocycleTable K c).choose_spec.choose
  let s := (cechUnitsEquiv P 2).symm (Additive.ofMul fun t => u (t 0) (t 1))
  refine realize P c s ?_
  intro g h i
  let a : Fin 3 → Field.absoluteGaloisGroup K := ![g, h, i]
  let t : Fin 2 → Gal(P.E/K) :=
    fun j => (sepAutomorphism (g⁻¹ * a j.succ)).restrictNormal P.E
  have ht (j : Fin 2) (x : P.E) :
      sepAutomorphism (a 0) (P.E.val (t j x)) = sepAutomorphism (a j.succ) (P.E.val x) := by
    have he : P.E.val (t j x) = sepAutomorphism (g⁻¹ * a j.succ) (P.E.val x) :=
      (sepAutomorphism (g⁻¹ * a j.succ)).restrictNormal_commutes P.E x
    rw [he]
    change sepAutomorphism (g * (g⁻¹ * a j.succ)) _ = _
    rw [mul_inv_cancel_left]
  apply Additive.toMul.injective
  apply Units.ext
  rw [unitPointValue_coordinates P 2 a t ht, show cechUnitsEquiv P 2 s = _ from
    (cechUnitsEquiv P 2).apply_symm_apply _]
  exact (finiteCocycleTable K c).choose_spec.choose_spec g h i

end WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted
