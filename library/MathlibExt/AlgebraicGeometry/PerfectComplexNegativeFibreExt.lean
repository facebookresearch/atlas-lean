/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
import MathlibExt.AlgebraicGeometry.AffineEtaleModuleUnit
import MathlibExt.AlgebraicGeometry.SmallEtaleDerivedPullbackStalks
import MathlibExt.Algebra.Homology.PerfectComplexConcentration
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Data.Int.Interval

/-!
# Negative self-extensions of perfect complexes after base change

If the derived inverse images of a perfect object of the small étale derived category of an affine
scheme to the spectra of all fields have no negative self-extensions, then neither have its derived
inverse images to arbitrary schemes.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
open MathlibExt.AlgebraicGeometry.SmallEtaleDerivedPullback
open MathlibExt.AlgebraicGeometry.SmallEtaleModuleScalars
open MathlibExt.AlgebraicGeometry.AffineEtaleModuleUnit
open MathlibExt.Algebra.Homology.PerfectComplexConcentration

universe u

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectComplexNegativeFibreExt

attribute [local instance] HasDerivedCategory.standard

private theorem subsingleton_hom_shift_iff {C : Type*} [Category* C] [HasShift C ℤ] {E E' : C}
    (e : E ≅ E') (i : ℤ) : Subsingleton (E ⟶ E⟦i⟧) ↔ Subsingleton (E' ⟶ E'⟦i⟧) :=
  (Iso.homCongr e ((shiftFunctor C i).mapIso e)).subsingleton_congr

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {A : CommRingCat.{u}} {X Y : Scheme.{u}}

/-- The small étale module associated to a finite projective module has projective stalks. -/
private theorem hasProjectiveStalks_functor_obj (J : AffineEtaleModuleSource O A)
    (V : ModuleCat.{u} A) [Module.Finite A V] [Module.Projective A V] :
    HasProjectiveStalks (J.functor.obj V) := by
  intro Ω _ _ s
  let S := SheafOfModules.stalkFunctor (Scheme.pointSmallEtale s)
    (R := etaleStructureRing O (Spec A))
  refine projective_map_of_finite_projective V (J.functor ⋙ S) ?_
  exact Projective.of_iso (S.mapIso (unitIso J)).symm
    (SheafOfModules.projective_stalkFunctor_unit _)

/-- A homomorphism from a ring to the global functions of a scheme makes the category of small étale
modules linear over the ring. -/
private abbrev linearOfFunctions (O : ∀ X : Scheme.{u}, EtaleStructureSource X) {B : Type u}
    [CommRing B] (f : B →+* Γ(X, ⊤)) : Linear B (EtaleModules O X) :=
  Linear.ofRingMorphism ((scalarRingHom O X).comp f)

private theorem linearOfFunctions_smul_id {B : Type u} [CommRing B] (f : B →+* Γ(X, ⊤)) (b : B)
    (M : EtaleModules O X) :
    letI := linearOfFunctions O f
    b • 𝟙 M = (scalarRingHom O X (f b)).app M :=
  Category.comp_id ((scalarRingHom O X (f b)).app M)

variable (J : AffineEtaleModuleSource O A) (p : Y ⟶ Spec A) (q : X ⟶ Y)
  (D : EtaleRingedMapSource O p) (D' : EtaleRingedMapSource O q)

private theorem functor_pullback_map_smul_id (a : A) :
    (J.functor ⋙ etaleModulePullback D).map (a • 𝟙 (ModuleCat.of A A)) =
      (scalarRingHom O Y (p.appTop.hom ((Scheme.ΓSpecIso A).inv.hom a))).app
        ((J.functor ⋙ etaleModulePullback D).obj (ModuleCat.of A A)) := by
  rw [Functor.comp_map, functor_map_smul_id, pullback_map_scalarRingHom_app]
  rfl

/-- The inverse image of the module associated to the coordinate ring to a nonempty scheme is not
zero. -/
private theorem not_isZero_pullback_obj [Nonempty Y] :
    ¬ IsZero ((J.functor ⋙ etaleModulePullback D).obj (ModuleCat.of A A)) := by
  intro h
  let := D.continuous
  let U : (Spec A).Etale := MorphismProperty.Over.mk ⊤ (𝟙 (Spec A)) inferInstance
  let V : Y.Etale := (etaleBaseChange p).obj U
  let g : SheafOfModules.unit (etaleStructureRing O (Spec A)) ⟶
      (etaleModulePushforward D).obj (SheafOfModules.unit (etaleStructureRing O Y)) :=
    SheafOfModules.unitToPushforwardObjUnit D.ringMap
  have h₁ : (unitIso J).hom ≫ g = 0 :=
    ((etalePullPushAdjunction D).homEquiv _ _).symm.injective (h.eq_of_src _ _)
  have h₂ : g = 0 := by
    rw [← cancel_epi (unitIso J).hom, h₁, comp_zero]
  have h₃ : (1 : Γ(V.left, ⊤)) = 0 := by
    have h₄ := congrArg (fun q => (q.val.app (op U)).hom (1 : Γ(U.left, ⊤))) h₂
    exact (map_one (D.ringMap.hom.app (op U)).hom).symm.trans h₄
  have : IsIso V.hom := inferInstanceAs (IsIso (pullback.snd (𝟙 (Spec A)) p))
  have : Nonempty V.left := ⟨(inv V.hom).base (Classical.arbitrary Y)⟩
  exact one_ne_zero h₃

variable (P : StrictPerfectComplex A)

/-- The derived inverse image of the object associated to a strict perfect complex is the termwise
inverse image. -/
private def derivedPullbackIso (L : EtaleDerivedPullbackSource D) :
    (etaleDerivedPullback L).obj (associatedEtaleDerived J P.complex) ≅
      DerivedCategory.Q.obj (((J.functor ⋙ etaleModulePullback D).mapHomologicalComplex
        (.up ℤ)).obj P.complex) :=
  have : (associatedEtaleComplex J P.complex).IsStrictlyLE P.upper := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi => J.functor.map_isZero (P.outside i (.inr hi))
  have := P.finite
  have := P.projective
  have := isIso_derivedPullbackCounit_app L (associatedEtaleComplex J P.complex) P.upper
    fun j => hasProjectiveStalks_functor_obj J (P.complex.X j)
  asIso ((etaleDerivedPullbackCounit L).app (associatedEtaleComplex J P.complex))

/-- The iterated derived inverse image of the object associated to a strict perfect complex is the
termwise iterated inverse image. -/
private def derivedPullbackCompIso (L : EtaleDerivedPullbackSource D)
    (L' : EtaleDerivedPullbackSource D') :
    (etaleDerivedPullback L').obj ((etaleDerivedPullback L).obj
      (associatedEtaleDerived J P.complex)) ≅
        DerivedCategory.Q.obj (((J.functor ⋙ etaleModulePullback D ⋙
          etaleModulePullback D').mapHomologicalComplex (.up ℤ)).obj P.complex) :=
  let R := ((J.functor ⋙ etaleModulePullback D).mapHomologicalComplex (.up ℤ)).obj P.complex
  have : CochainComplex.IsStrictlyLE R P.upper := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi => (J.functor ⋙ etaleModulePullback D).map_isZero (P.outside i (.inr hi))
  have := P.finite
  have := P.projective
  have := isIso_derivedPullbackCounit_app L' R P.upper
    fun j => (hasProjectiveStalks_functor_obj J (P.complex.X j)).modulePullback D
  (etaleDerivedPullback L').mapIso (derivedPullbackIso J p D P L) ≪≫
    asIso ((etaleDerivedPullbackCounit L').app R)

variable {J P} {L : EtalePullbackSystem O}

private theorem exists_isExactAt
    (h : HasNoNegativeFibreExt L A (associatedEtaleDerived J P.complex)) (I : Ideal A) [I.IsPrime] :
    ∃ d : ℤ, ∀ i, i ≠ d → IsExactAt I.ResidueField P.complex i := by
  have := P.finite
  have := P.projective
  let g : A ⟶ CommRingCat.of I.ResidueField := CommRingCat.ofHom (algebraMap A I.ResidueField)
  let := linearOfFunctions O (Scheme.ΓSpecIso (.of I.ResidueField)).inv.hom
  refine exists_isExactAt_of_subsingleton P.complex I
    (J.functor ⋙ etaleModulePullback (L.ringed (Spec.map g))) (fun a => ?_)
      (not_isZero_pullback_obj J _ _) fun j hj => ?_
  · rw [linearOfFunctions_smul_id, functor_pullback_map_smul_id]
    exact congrArg (fun q => (scalarRingHom O _ (q.hom a)).app _)
      (Scheme.ΓSpecIso_inv_naturality g).symm
  · rw [← subsingleton_hom_shift_iff (derivedPullbackIso J _ _ P (L.derived (Spec.map g)))]
    exact h I.ResidueField (algebraMap A I.ResidueField) j hj

private theorem subsingleton_of_strictPerfectComplex
    (h : HasNoNegativeFibreExt L A (associatedEtaleDerived J P.complex)) (i : ℤ) (hi : i < 0) :
    let E := (etaleDerivedPullback (L.derived q)).obj ((etaleDerivedPullback (L.derived p)).obj
      (associatedEtaleDerived J P.complex))
    Subsingleton (E ⟶ E⟦i⟧) := by
  have := P.finite
  have := P.projective
  let f : A →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso A).inv ≫ p.appTop ≫ q.appTop).hom
  let := linearOfFunctions O (RingHom.id Γ(X, ⊤))
  refine (subsingleton_hom_shift_iff
    (derivedPullbackCompIso J p q _ _ P (L.derived p) (L.derived q)) i).2 ?_
  refine subsingleton_of_forall_residueField f
    (J.functor ⋙ etaleModulePullback (L.ringed p) ⋙ etaleModulePullback (L.ringed q)) (fun a => ?_)
      (Finset.Icc P.lower P.upper)
        (fun j hj => P.outside j (by simpa [Finset.mem_Icc, imp_iff_not_or] using hj))
          (fun I _ => exists_isExactAt h (I.comap f)) i hi
  rw [linearOfFunctions_smul_id]
  exact (congrArg (etaleModulePullback (L.ringed q)).map
    (functor_pullback_map_smul_id J p _ a)).trans (pullback_map_scalarRingHom_app (L.ringed q) _ _)

-- Let `E` be a perfect object of the small étale derived category of an affine scheme `Spec A`,
-- presented by a bounded complex of finite projective `A`-modules, such that the derived inverse
-- image of `E` to the spectrum of every field `K` with a ring homomorphism from `A` to `K` has no
-- negative self-extensions. Then, for all morphisms of schemes `q : X ⟶ Y` and `p : Y ⟶ Spec A`,
-- the derived inverse image along `q` of the derived inverse image of `E` along `p` has no negative
-- self-extensions.
public theorem subsingleton_derivedPullback_of_hasNoNegativeFibreExt
    {E : EtaleDerived O (Spec A)} (hE : IsAffinePerfect J E) (h : HasNoNegativeFibreExt L A E)
    (p : Y ⟶ Spec A) (q : X ⟶ Y) (i : ℤ) (hi : i < 0) :
    Subsingleton ((etaleDerivedPullback (L.derived q)).obj
        ((etaleDerivedPullback (L.derived p)).obj E) ⟶
      ((etaleDerivedPullback (L.derived q)).obj
        ((etaleDerivedPullback (L.derived p)).obj E))⟦i⟧) := by
  obtain ⟨P, ⟨e⟩⟩ := hE
  have hP : HasNoNegativeFibreExt L A (associatedEtaleDerived J P.complex) := fun K _ f j hj =>
    (subsingleton_hom_shift_iff ((etaleDerivedPullback (L.derived _)).mapIso e) j).1 (h K f j hj)
  exact (subsingleton_hom_shift_iff ((etaleDerivedPullback (L.derived q)).mapIso
    ((etaleDerivedPullback (L.derived p)).mapIso e)) i).2
      (subsingleton_of_strictPerfectComplex p q hP i hi)

end MathlibExt.AlgebraicGeometry.PerfectComplexNegativeFibreExt
