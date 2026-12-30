/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGInductionCoherenceModels

/-!
# Induction and shifts of DG bimodules

For cofibrant shift models of a bimodule and its induction, the adjunction mate of the
normalized shifted unit is a homotopy equivalence.
-/

open CategoryTheory Opposite CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGInductionCoherenceModels

universe u

noncomputable section

variable {k : Type u} [Field k] {C : DGCat k} {n : ℤ}

section

variable {P : RightModule k C} (S : ModuleShiftModel P n)

private def shiftIso (x : Cᵒᵖ) (r q : ℤ) (h : r + n = q) :
    (S.module.toEnrichedFunctor.obj x).X r ≅ (P.toEnrichedFunctor.obj x).X q :=
  (HomologicalComplex.eval _ _ r).mapIso (S.valueIso x) ≪≫
    (P.toEnrichedFunctor.obj x).shiftFunctorObjXIso n r q h.symm

private lemma shiftIso_action (x y : Cᵒᵖ) (p : ℤ) (a : DGHom k p x y)
    (r q s : ℤ) (h : r + n = q) (h' : q + p = s) :
    (S.module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r (r + p) rfl ≫
        (shiftIso S y (r + p) s (by omega)).hom =
      (p * n).negOnePow • ((shiftIso S x r q h).hom ≫
        (P.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v q s h') := by
  subst q
  have hs : r + p + n = s := by omega
  subst hs
  simp only [shiftIso, Iso.trans_hom, Functor.mapIso_hom, HomologicalComplex.eval_map]
  rw [← Category.assoc, S.action_eq, shiftActionDegree, mul_comm n p]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

private def fromShift : DGHom k n S.module P :=
  (DGFunctor.dgHomEquiv k S.module P n).symm
    ⟨fun x => (Cochain.mk fun r q h => (shiftIso S x r q h).hom : Cochain _ _ n), by
      rw [DGFunctor.mem_natTransSubmodule, DGFunctor.isNatural_iff]
      intro x y p a
      rw [dgComp_linearHomComplex, dgComp_linearHomComplex, mul_comm n p, smul_smul,
        Int.units_mul_self, one_smul]
      refine Cochain.ext _ _ fun r s hrs => ?_
      rw [Cochain.units_smul_v, Cochain.comp_v _ _ _ r (r + p) s rfl (by omega),
        Cochain.comp_v _ _ _ r (r + n) s rfl (by omega), Cochain.mk_v, Cochain.mk_v]
      rw [shiftIso_action S x y p a r (r + n) s rfl (by omega), smul_smul,
        Int.units_mul_self, one_smul]⟩

private lemma fromShift_v (x : Cᵒᵖ) (r q : ℤ) (h : r + n = q) :
    (DGFunctor.dgApp k n x (fromShift S) : Cochain _ _ n).v r q h =
      (shiftIso S x r q h).hom := by
  rw [fromShift, DGFunctor.dgApp_dgHomEquiv_symm_apply]
  rfl

private def toShift : DGHom k (-n) P S.module :=
  (n * -n).negOnePow • (DGFunctor.dgHomEquiv k P S.module (-n)).symm
    ⟨fun x => (Cochain.mk fun q r h => (shiftIso S x r q (by omega)).inv : Cochain _ _ (-n)), by
      rw [DGFunctor.mem_natTransSubmodule, DGFunctor.isNatural_iff]
      intro x y p a
      rw [dgComp_linearHomComplex, dgComp_linearHomComplex, mul_comm (-n) p, smul_smul,
        Int.units_mul_self, one_smul, mul_neg, Int.negOnePow_neg]
      refine Cochain.ext _ _ fun q s hqs => ?_
      rw [Cochain.units_smul_v, Cochain.comp_v _ _ _ q (q + p) s rfl (by omega),
        Cochain.comp_v _ _ _ q (q + -n) s rfl (by omega), Cochain.mk_v, Cochain.mk_v]
      have hs : q + -n + p = s := by omega
      subst hs
      rw [← cancel_epi (shiftIso S x (q + -n) q (by omega)).hom,
        ← cancel_mono (shiftIso S y (q + -n + p) (q + p) (by omega)).hom]
      simp only [Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
      exact (shiftIso_action S x y p a (q + -n) q (q + p) (by omega) rfl).symm⟩

private lemma toShift_v (x : Cᵒᵖ) (q r : ℤ) (h : q + -n = r) :
    (DGFunctor.dgApp k (-n) x (toShift S) : Cochain _ _ (-n)).v q r h =
      (n * -n).negOnePow • (shiftIso S x r q (by omega)).inv := by
  rw [toShift, map_zsmul_unit, DGFunctor.dgApp_dgHomEquiv_symm_apply]
  rfl

private lemma fromShift_toShift :
    dgComp k (fromShift S) (toShift S) (add_neg_cancel n) = dgId k S.module := by
  refine DGFunctor.dgHom_ext k fun x => ?_
  rw [DGFunctor.dgApp_dgComp, DGFunctor.dgApp_dgId, dgId_linearHomComplex]
  refine Cochain.ext₀ _ _ fun r => ?_
  rw [dgComp_v k _ _ _ r (r + n) r rfl (by omega), fromShift_v, toShift_v,
    Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul, Iso.hom_inv_id,
    Cochain.ofHom_v, HomologicalComplex.id_f]

private lemma toShift_fromShift :
    dgComp k (toShift S) (fromShift S) (neg_add_cancel n) = dgId k P := by
  refine DGFunctor.dgHom_ext k fun x => ?_
  rw [DGFunctor.dgApp_dgComp, DGFunctor.dgApp_dgId, dgId_linearHomComplex]
  refine Cochain.ext₀ _ _ fun q => ?_
  rw [dgComp_v k _ _ _ q (q + -n) q rfl (by omega), toShift_v, fromShift_v,
    Linear.units_smul_comp, mul_comm (-n) n, smul_smul, Int.units_mul_self, one_smul,
    Iso.inv_hom_id, Cochain.ofHom_v, HomologicalComplex.id_f]

end

private def strictEquivalence {P Q : RightModule k C} (m : P ⟶ Q) (g : DGHom k 0 Q P)
    (hl : dgComp k (moduleCycle m) g rfl = dgId k P)
    (hr : dgComp k g (moduleCycle m) rfl = dgId k Q) : ModuleHomotopyEquivalence m := by
  have hg := dgDifferential_eq_zero_of_dgComp_eq_dgId k
    (f := moduleCycle m) (g := g) ((mem_dgCycles k).mp
      (DGFunctor.homEquivDGCycles k P Q m).property) rfl hl hr
  let i := (DGFunctor.homEquivDGCycles k Q P).symm ⟨g, (mem_dgCycles k).mpr hg⟩
  have hi : (DGFunctor.homEquivDGCycles k Q P i).val = g :=
    congrArg Subtype.val ((DGFunctor.homEquivDGCycles k Q P).apply_symm_apply _)
  refine ⟨i, 0, 0, ?_, ?_⟩
  · rw [map_zero, moduleCycle, DGFunctor.homEquivDGCycles_comp, dgCompZero_def, hi]
    exact (sub_eq_zero.mpr hl).symm
  · rw [map_zero, moduleCycle, DGFunctor.homEquivDGCycles_comp, dgCompZero_def, hi]
    exact (sub_eq_zero.mpr hr).symm

private def comparisonEquivalence {P Q : RightModule k C} (S : ModuleShiftModel Q n)
    (m : P ⟶ S.module) (a : DGHom k n P Q) (b : DGHom k (-n) Q P)
    (h : dgComp k (moduleCycle m) (fromShift S) (zero_add n) = a)
    (hab : dgComp k a b (add_neg_cancel n) = dgId k P)
    (hba : dgComp k b a (neg_add_cancel n) = dgId k Q) : ModuleHomotopyEquivalence m := by
  refine strictEquivalence m (dgComp k (fromShift S) b (add_neg_cancel n)) ?_ ?_
  · rw [← dgComp_assoc k _ _ _ (zero_add n) (add_neg_cancel n) (by omega : 0 + n + -n = 0),
      h, hab]
  · have hb : dgComp k b (moduleCycle m) (add_zero (-n)) = toShift S := by
      rw [← dgComp_dgId k (dgComp k b (moduleCycle m) (add_zero (-n))), ← fromShift_toShift S,
        ← dgComp_assoc k _ _ _ (neg_add_cancel n) (add_neg_cancel n) (by omega : -n + n + -n = -n),
        dgComp_assoc k b (moduleCycle m) _ _ (zero_add n) (by omega : -n + 0 + n = 0),
        h, hba, dgId_dgComp]
    rw [dgComp_assoc k _ _ _ (add_neg_cancel n) (add_zero (-n)) (by omega : n + -n + 0 = 0),
      hb, fromShift_toShift]

private lemma transport_v {K K' V V' : Cochains k} (hK : K = K') (hV : V = V')
    {a : Cochain K V n} {a' : Cochain K' V' n} (h : HEq a a') (r : ℤ) :
    a.v r (r + n) rfl ≫ (eqToIso hV).hom.f (r + n) =
      (eqToIso hK).hom.f r ≫ a'.v r (r + n) rfl := by
  subst K' V'
  cases h
  simp

variable {A B : DGCat k} {f : A ⟶ B} {T : EnvelopingMap f} {R : RestrictionModel T.functor}
  {L : ExtensionModel T.functor R} {M : DGDerivedModules k (enveloping A A)}
  {SM : CofibrantShiftModel M n} {SN : CofibrantShiftModel (L.functor.obj M) n}

private lemma restrict_v {P Q : RightModule k (enveloping B B)} (a : DGHom k n P Q)
    (x : A) (y : Aᵒᵖ) (r : ℤ) :
    (DGFunctor.dgApp k n (moduleIndex A A x y) (R.functor.dgMap n a) : Cochain _ _ n).v
        r (r + n) rfl ≫ (restrictionValueIso T R Q x y).hom.f (r + n) =
      (restrictionValueIso T R P x y).hom.f r ≫
        (DGFunctor.dgApp k n (moduleIndex B B (f.obj x) (op (f.obj y.unop))) a :
          Cochain _ _ n).v r (r + n) rfl := by
  have h := R.component_eq P Q n a (moduleIndex A A x y)
  change HEq _ (DGFunctor.dgApp k n (op (T.functor.obj (op x, y.unop))) a) at h
  rw [T.object_eq] at h
  unfold restrictionValueIso
  exact transport_v _ _ h r

set_option backward.isDefEq.respectTransparency false in
private lemma unitComparison (U : ShiftedInductionUnitModel L M n SM SN) :
    dgComp k (moduleCycle U.map) (R.functor.dgMap n (fromShift SN.toModuleShiftModel))
        (zero_add n) =
      dgComp k (fromShift SM.toModuleShiftModel) (L.unit M) (add_zero n) := by
  refine DGFunctor.dgHom_ext k fun z => ?_
  let x : A := z.unop.1.unop
  let y : Aᵒᵖ := op z.unop.2
  rw [DGFunctor.dgApp_dgComp, DGFunctor.dgApp_dgComp]
  refine Cochain.ext _ _ fun r q hrq => ?_
  subst q
  rw [dgComp_v k _ _ _ r r (r + n) (add_zero r) rfl,
    dgComp_v k _ _ _ r (r + n) (r + n) rfl (add_zero _), zero_mul, mul_zero, Int.negOnePow_zero,
    one_smul, one_smul, fromShift_v]
  apply (cancel_mono ((restrictionValueIso T R (L.functor.obj M).obj x y).hom.f (r + n))).mp
  erw [Category.assoc, restrict_v (R := R) (fromShift SN.toModuleShiftModel) x y r, fromShift_v,
    Category.assoc]
  simp only [shiftIso, Iso.trans_hom, Functor.mapIso_hom, HomologicalComplex.eval_map,
    Category.assoc, moduleCycle, DGFunctor.dgApp_homEquivDGCycles_apply]
  simpa only [moduleComponent, Cocycle.homOf, Cocycle.mk, DGNatTrans.dgApp_eq_dgClosedHom]
    using! U.normalized x y r

section

variable {D : DGCat k} {φ : C ⟶ D} {ρ : RestrictionModel φ} (E : ExtensionModel φ ρ)
  (X Y : DGDerivedModules k C) (V : RightModule k D)

private def mate (u : X.obj ⟶ ρ.functor.obj V) : (E.functor.obj X).obj ⟶ V :=
  (DGFunctor.homEquivDGCycles k _ _).symm ⟨(E.homIso X V).inv.f 0 (moduleCycle u), by
    rw [mem_dgCycles]
    have hu := (mem_dgCycles k).mp (DGFunctor.homEquivDGCycles k _ _ u).property
    change ((E.homIso X V).inv.f 0 ≫ _) (moduleCycle u) = 0
    rw [HomologicalComplex.Hom.comm, ModuleCat.comp_apply, moduleCycle, hu, map_zero]⟩

private lemma mate_eq (u : X.obj ⟶ ρ.functor.obj V) :
    (E.homIso X V).hom.f 0 (moduleCycle (mate E X V u)) = moduleCycle u := by
  rw [moduleCycle, mate, Equiv.apply_symm_apply]
  exact ((HomologicalComplex.eval _ _ 0).mapIso (E.homIso X V)).inv_hom_id_apply _

private lemma mate_comparison (u : X.obj ⟶ ρ.functor.obj V) (a : DGHom k n X Y)
    (b : DGHom k n V (E.functor.obj Y).obj)
    (h : dgComp k (moduleCycle u) (ρ.functor.dgMap n b) (zero_add n) =
      dgComp k (X := X.obj) (Y := Y.obj) a (E.unit Y) (add_zero n)) :
    dgComp k (moduleCycle (mate E X V u)) b (zero_add n) = E.functor.dgMap n a := by
  apply (ConcreteCategory.bijective_of_isIso ((E.homIso X (E.functor.obj Y).obj).hom.f n)).1
  rw [E.target_naturality, mate_eq, h]
  have hs := E.source_naturality X Y (E.functor.obj Y).obj n 0 n a
    (dgId k (E.functor.obj Y).obj) (add_zero n)
  rw [dgComp_dgId, E.hom_formula Y, ρ.functor.dgMap_dgId, dgComp_dgId] at hs
  exact hs.symm

private lemma map_inverse {p q : ℤ} (a : DGHom k p X Y) (b : DGHom k q Y X)
    (hpq : p + q = 0) (h : dgComp k (X := X.obj) (Y := Y.obj) (Z := X.obj) a b hpq =
      dgId k X.obj) :
    dgComp k (X := (E.functor.obj X).obj) (Y := (E.functor.obj Y).obj)
        (Z := (E.functor.obj X).obj) (E.functor.dgMap p a) (E.functor.dgMap q b) hpq =
      dgId k (E.functor.obj X).obj := by
  have hab : dgComp k a b hpq = dgId k X := by
    rw [DGFullSubcategory.dgComp_eq, DGFullSubcategory.dgId_eq, h]
  have he := E.functor.dgMap_dgComp a b hpq
  rw [hab, E.functor.dgMap_dgId, DGFullSubcategory.dgId_eq, DGFullSubcategory.dgComp_eq] at he
  exact he.symm

end

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

/-- Induction/shift commutation is the actual native enriched adjunction mate. -/
@[nolint defsWithUnderscore]
public def dg_diagram_induction_shift (k : Type u) [Field k] (A B : DGCat k)
    (f : A ⟶ B) (T : EnvelopingMap f) (R : RestrictionModel T.functor)
    (L : ExtensionModel T.functor R) (M : DGDerivedModules k (enveloping A A)) (n : ℤ)
    (SM : CofibrantShiftModel M n) (SN : CofibrantShiftModel (L.functor.obj M) n)
    (U : ShiftedInductionUnitModel L M n SM SN) : InductionShiftModel L M n SM SN U := by
  let X : DGDerivedModules k (enveloping A A) := ⟨SM.module, SM.cofibrant⟩
  let a : DGHom k n X M := fromShift SM.toModuleShiftModel
  let b : DGHom k (-n) M X := toShift SM.toModuleShiftModel
  refine ⟨mate L X SN.module U.map, mate_eq L X SN.module U.map,
    comparisonEquivalence SN.toModuleShiftModel _ (L.functor.dgMap n a) (L.functor.dgMap (-n) b)
      (mate_comparison L X M SN.module U.map a _ (unitComparison U)) ?_ ?_⟩
  · exact map_inverse L X M a b (add_neg_cancel n) (fromShift_toShift SM.toModuleShiftModel)
  · exact map_inverse L M X b a (neg_add_cancel n) (toShift_fromShift SM.toModuleShiftModel)

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
