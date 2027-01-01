/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGHomogeneousShiftComparison

/-!
# Values of induction on a specified shifted module

An enriched functor between the DG categories of cofibrant modules takes
the two homogeneous comparison maps to another inverse pair with the same
composition signs. These signs cancel on evaluation. Thus induction of
the shifted module itself has the required value isomorphisms and action.
-/

public noncomputable section

open CategoryTheory Opposite CochainComplex CochainComplex.HomComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGHomogeneousShiftComparison

namespace MathlibExt.CategoryTheory.DGInductionOfShift

universe u
variable {k : Type u} [Field k] {A B : DGCat k} {n : ℤ}
    (L : EnrichedFunctor (Cochains k) (DGDerivedModules k A) (DGDerivedModules k B))

set_option backward.isDefEq.respectTransparency false

private theorem image_comp {M N : DGDerivedModules k A} {p q : ℤ}
    (a : DGHom k p M N) (b : DGHom k q N M) (e : p + q = 0)
    (ab : dgComp k a b e = (p * q).negOnePow • dgId k M)
    (x : Bᵒᵖ) (r s : ℤ) (hrs : r + p = s) :
    (DGFunctor.dgApp k p x (L.dgMap p a) : Cochain _ _ p).v r s hrs ≫
      (DGFunctor.dgApp k q x (L.dgMap q b) : Cochain _ _ q).v s r (by omega) = 𝟙 _ := by
  have h := congrArg (L.dgMap 0) ab
  rw [EnrichedFunctor.dgMap_dgComp, Units.smul_def, map_zsmul, ← Units.smul_def,
    EnrichedFunctor.dgMap_dgId, DGFullSubcategory.dgComp_eq, DGFullSubcategory.dgId_eq] at h
  have g := congrArg (DGFunctor.dgApp k 0 x) h
  rw [DGFunctor.dgApp_dgComp, Units.smul_def, map_zsmul, ← Units.smul_def,
    DGFunctor.dgApp_dgId, dgId_linearHomComplex] at g
  have v := congrArg (fun z : Cochain _ _ 0 => z.v r r (add_zero _)) g
  rw [dgComp_v k _ _ _ r s r hrs (by omega), Cochain.units_smul_v, Cochain.ofHom_v,
    HomologicalComplex.id_f] at v
  have w := congrArg ((p * q).negOnePow • ·) v
  simpa only [smul_smul, Int.units_mul_self, one_smul] using w

private theorem value_comparison {U V : RightModule k B} (a : DGHom k n U V)
    (ha : dgDifferential k n a = 0) (x : Bᵒᵖ)
    (hi : ∀ r, IsIso ((DGFunctor.dgApp k n x a : Cochain _ _ n).v r (r + n) rfl)) :
    ∃ e : U.toEnrichedFunctor.obj x ≅ (V.toEnrichedFunctor.obj x)⟦n⟧,
      ∀ (r s : ℤ) (hrs : r + n = s),
        e.hom.f r ≫ ((V.toEnrichedFunctor.obj x).shiftFunctorObjXIso n r s hrs.symm).hom =
          (DGFunctor.dgApp k n x a : Cochain _ _ n).v r s hrs := by
  have h : δ n (n + 1) (DGFunctor.dgApp k n x a : Cochain _ _ n) = 0 := by
    rw [← dgDifferential_linearHomComplex, ← DGFunctor.dgApp_dgDifferential, ha, map_zero]
  let z : Cocycle _ _ n := Cocycle.mk _ _ rfl h
  let g := Cocycle.homOf (z.rightShift n 0 (zero_add _))
  have comp (r s : ℤ) (hrs : r + n = s) :
      g.f r = (DGFunctor.dgApp k n x a : Cochain _ _ n).v r s hrs ≫
        ((V.toEnrichedFunctor.obj x).shiftFunctorObjXIso n r s hrs.symm).inv :=
    Cochain.rightShift_v _ n 0 (zero_add _) r r (add_zero _) s hrs
  have : ∀ r, IsIso (g.f r) := by
    intro r
    rw [comp r (r + n) rfl]
    have := hi r
    infer_instance
  have := HomologicalComplex.Hom.isIso_of_components g
  refine ⟨asIso g, fun r s hrs => ?_⟩
  rw [asIso_hom, comp r s hrs, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem induced_action {U V : RightModule k B} (a : DGHom k n U V)
    (e : ∀ x : Bᵒᵖ, U.toEnrichedFunctor.obj x ≅ (V.toEnrichedFunctor.obj x)⟦n⟧)
    (comp : ∀ x r s (hrs : r + n = s),
      (e x).hom.f r ≫ ((V.toEnrichedFunctor.obj x).shiftFunctorObjXIso n r s hrs.symm).hom =
        (DGFunctor.dgApp k n x a : Cochain _ _ n).v r s hrs)
    (x y : Bᵒᵖ) (p r : ℤ) (f : DGHom k p x y) :
    (U.toEnrichedFunctor.dgMap p f : Cochain _ _ p).v r (r + p) rfl ≫ (e y).hom.f (r + p) =
      (e x).hom.f r ≫ shiftActionDegree V n x y p r f := by
  have h := DGFunctor.dgComp_dgMap_dgApp k a f (rfl : p + n = p + n) (add_comm n p)
  have v := congrArg (fun z : Cochain _ _ (p + n) => z.v r (r + p + n) (by omega)) h
  rw [dgComp_v k _ _ _ r (r + p) (r + p + n) rfl rfl, Cochain.units_smul_v,
    dgComp_v k _ _ _ r (r + n) (r + p + n) rfl (by omega)] at v
  have w := congrArg ((p * n).negOnePow • ·) v
  simp only [smul_smul, ← mul_assoc, Int.units_mul_self, one_mul, one_smul] at w
  rw [← cancel_mono ((V.toEnrichedFunctor.obj y).shiftFunctorObjXIso n (r + p)
    (r + p + n) rfl).hom, Category.assoc, comp y (r + p) _ rfl, w,
    ← comp x r (r + n) rfl, shiftActionDegree]
  simp only [Category.assoc, Linear.units_smul_comp, Linear.comp_units_smul, Iso.inv_hom_id,
    Category.comp_id]

/-- For an enriched functor between DG categories of cofibrant modules over a
field and a given cofibrant shift by `n`, its image has the shifted values
and signed action. The same homogeneous map identifies the original shift
and, after application of the functor, the image shift in every degree. -/
theorem exists_induced {M : DGDerivedModules k A} (S : CofibrantShiftModel M n) :
    let U : DGDerivedModules k A := ⟨S.module, S.cofibrant⟩
    ∃ a : DGHom k n U M,
      (∀ (x : Aᵒᵖ) (r : ℤ),
        (DGFunctor.dgApp k n x (a : DGHom k n U.obj M.obj) : Cochain _ _ n).v r (r + n) rfl =
          (S.valueIso x).hom.f r ≫
            ((M.obj.toEnrichedFunctor.obj x).shiftFunctorObjXIso n r (r + n) rfl).hom) ∧
      ∃ e : ∀ x : Bᵒᵖ, (L.obj U).obj.toEnrichedFunctor.obj x ≅
          ((L.obj M).obj.toEnrichedFunctor.obj x)⟦n⟧,
        (∀ (x : Bᵒᵖ) (r : ℤ),
          (e x).hom.f r ≫
            (((L.obj M).obj.toEnrichedFunctor.obj x).shiftFunctorObjXIso n r (r + n) rfl).hom =
            (DGFunctor.dgApp k n x (L.dgMap n a) : Cochain _ _ n).v r (r + n) rfl) ∧
        ∀ (x y : Bᵒᵖ) (p r : ℤ) (f : DGHom k p x y),
          ((L.obj U).obj.toEnrichedFunctor.dgMap p f : Cochain _ _ p).v r (r + p) rfl ≫
            (e y).hom.f (r + p) =
          (e x).hom.f r ≫ shiftActionDegree (L.obj M).obj n x y p r f := by
  intro U
  obtain ⟨a, ha, ea, b, ab, ba⟩ := exists_comparison S.toModuleShiftModel
  let u := L.dgMap (X := U) (Y := M) n a
  let v := L.dgMap (X := M) (Y := U) (-n) b
  have hu : dgDifferential k n (X := (L.obj U).obj) (Y := (L.obj M).obj) u = 0 :=
    L.dgDifferential_dgMap_eq_zero (X := U) (Y := M) ha
  have hi (x : Bᵒᵖ) (r : ℤ) :
      IsIso ((DGFunctor.dgApp k n x u : Cochain _ _ n).v r (r + n) rfl) := by
    refine ⟨⟨(DGFunctor.dgApp k (-n) x v : Cochain _ _ (-n)).v (r + n) r (by omega), ?_, ?_⟩⟩
    · exact image_comp L (M := U) (N := M) a b (add_neg_cancel _)
        (by rw [DGFullSubcategory.dgComp_eq, DGFullSubcategory.dgId_eq]; exact ab) x r (r + n) rfl
    · exact image_comp L (M := M) (N := U) b a (neg_add_cancel _)
        (by rw [DGFullSubcategory.dgComp_eq, DGFullSubcategory.dgId_eq]; exact ba)
        x (r + n) r (by omega)
  choose e he using fun x => value_comparison u hu x (hi x)
  exact ⟨a, fun x r => ea x r _ rfl, e, fun x r => he x r _ rfl, induced_action u e he⟩

end MathlibExt.CategoryTheory.DGInductionOfShift
