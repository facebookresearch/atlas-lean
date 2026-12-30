/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.OpenDeligneSymbolSources
import MathlibExt.AlgebraicGeometry.CurveVectorBundles
import MathlibExt.AlgebraicGeometry.DeligneCubicalModels.Internal.KoszulTransfer
import MathlibExt.AlgebraicGeometry.HitchinFamilyMap.LocalPull
import MathlibExt.AlgebraicGeometry.MarkedEvaluationTangentChainRule
import MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders
import MathlibExt.AlgebraicGeometry.SphericalTwists.TwistComparison
import MathlibExt.AlgebraicGeometry.SymbolFieldEvaluation
import MathlibExt.AlgebraicGeometry.SymbolFilteredComparison
import MathlibExt.AlgebraicGeometry.SymbolSectionDetection
import MathlibExt.AlgebraicGeometry.SymbolShiftComparison

/-!
# Independence of the canonical regular section of a Deligne pairing

Let `f : X ⟶ Y` be a morphism of schemes in the finite-Tor scope of relative dimension `n`, so that
`Y` is normal and integral. Fix determinant sources, module sheaves `L 0, …, L n` on `X`, affine
presentations of the derived direct images of their subset tensors, a line bundle on `Y` which
represents the Deligne pairing, and a strongly regular tuple of sections of the `L i`. A canonical
regular section (`MathlibExt.AlgebraicGeometry.OpenDeligneSymbolSources.CanonicalRegularSection`) is
a global section of this line bundle whose pullback to every affine scheme over some dense open
subset of `Y` is the canonical evaluation of the Koszul complex of the restricted sections. It
depends neither on the dense open subset nor on the comparisons and Koszul complexes chosen over it.

As in the definition of these sections, the existence of derived pullbacks, derived direct images
and derived extensions of scalars, the exactness of the tilde functors, and the invertibility of the
determinant modules of finite projective modules are hypotheses.

## Main results

* `WantedExt.AlgebraicGeometry.DeligneCubicalModels.regularSection_independent`: two canonical
  regular sections with the same sources, line bundle and tuple of sections have the same global
  section.

## References

Yuan--Zhang, arXiv:2105.13587v9, Section4.2.1, pp107--110, Theorem4.1.3; Knudsen--Mumford,
Sections1--2; Ducrot's determinant cubical structure and tensor quotient extension.
-/

set_option autoImplicit false

noncomputable section

namespace WantedExt.AlgebraicGeometry.DeligneCubicalModels

section Transfer

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category CategoryTheory.Pretriangulated
open CategoryTheory.Functor (associator whiskerLeft whiskerRight)
open HomologicalComplex DerivedCategory _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.DeligneCubicalModels.Internal
open AffineDerivedCoefficientModules CanonicalKoszulDeterminants DeligneSymbolModels
open DeterminantPullbackCoherence FiniteCoverLocalComparison FourierMukai GenericSectionMaps
open OpenDeligneSymbolSources RelativeDeterminantPairings

set_option backward.isDefEq.respectTransparency false
set_option linter.concreteInstances false

attribute [local instance] HasDerivedCategory.standard HasFiniteBiproducts.of_hasFiniteProducts

/-! ### Derived direct images over an open subset of the base -/

section OpenSubset

variable [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]
  {X Y T : Scheme.{0}} {f : X ⟶ Y} {U V : Y.Opens}

-- The derived direct image along `f`, pulled back along `a`.
private abbrev direct (f : X ⟶ Y) (a : T ⟶ Y) : FourierMukai.D X ⥤ FourierMukai.D T :=
  derivedPushforward f ⋙ derivedPullback a

-- Along a map to `U`, derived direct images are computed over `U` after termwise restriction.
private def transferHom (B : DerivedOpenBaseChange f U) {r : T ⟶ U.toScheme}
    (c : CompositionData r U.ι) {a : T ⟶ Y} (h : r ≫ U.ι = a) :
    DerivedCategory.Q ⋙ direct f a ⟶
      pullC (f ⁻¹ᵁ U).ι ⋙ DerivedCategory.Q ⋙ direct (restrictedMap f U) r := by
  subst h
  exact whiskerLeft DerivedCategory.Q
      (whiskerLeft (derivedPushforward f) c.comparison.inv ≫
        (associator (derivedPushforward f) (derivedPullback U.ι) (derivedPullback r)).inv ≫
        whiskerRight B.comparison.hom (derivedPullback r) ≫
        (associator (derivedPullback (f ⁻¹ᵁ U).ι) (derivedPushforward (restrictedMap f U))
          (derivedPullback r)).hom) ≫
    (associator DerivedCategory.Q (derivedPullback (f ⁻¹ᵁ U).ι)
      (direct (restrictedMap f U) r)).inv ≫
    whiskerRight (derivedPullbackCounit (f ⁻¹ᵁ U).ι) (direct (restrictedMap f U) r) ≫
    (associator (pullC (f ⁻¹ᵁ U).ι) DerivedCategory.Q (direct (restrictedMap f U) r)).hom

private instance isIso_transferHom (B : DerivedOpenBaseChange f U) {r : T ⟶ U.toScheme}
    (c : CompositionData r U.ι) {a : T ⟶ Y} (h : r ≫ U.ι = a) : IsIso (transferHom B c h) := by
  subst h
  have : IsIso (whiskerRight (derivedPullbackCounit (f ⁻¹ᵁ U).ι)
    (direct (restrictedMap f U) r)) := inferInstance
  dsimp only [transferHom]
  infer_instance

private instance instCommShiftTransferHom [DerivedFunctorShiftSources]
    (B : DerivedOpenBaseChange f U) {r : T ⟶ U.toScheme} (c : CompositionData r U.ι) {a : T ⟶ Y}
    (h : r ≫ U.ι = a) : NatTrans.CommShift (transferHom B c h) ℤ := by
  subst h
  have := commShift_composition _ _ c
  have := commShift_baseChange B
  dsimp only [transferHom]
  infer_instance

-- The comparison of the derived direct images computed over two open subsets of the base.
private def crossHom (A : DerivedOpenBaseChange f V) (B : DerivedOpenBaseChange f U)
    {q : T ⟶ V.toScheme} {r : T ⟶ U.toScheme} (b : CompositionData q V.ι)
    (c : CompositionData r U.ι) {a : T ⟶ Y} (hq : q ≫ V.ι = a) (hr : r ≫ U.ι = a) :
    pullC (f ⁻¹ᵁ V).ι ⋙ DerivedCategory.Q ⋙ direct (restrictedMap f V) q ⟶
      pullC (f ⁻¹ᵁ U).ι ⋙ DerivedCategory.Q ⋙ direct (restrictedMap f U) r :=
  inv (transferHom A b hq) ≫ transferHom B c hr

private instance isIso_crossHom (A : DerivedOpenBaseChange f V) (B : DerivedOpenBaseChange f U)
    {q : T ⟶ V.toScheme} {r : T ⟶ U.toScheme} (b : CompositionData q V.ι)
    (c : CompositionData r U.ι) {a : T ⟶ Y} (hq : q ≫ V.ι = a) (hr : r ≫ U.ι = a) :
    IsIso (crossHom A B b c hq hr) := by
  unfold crossHom
  infer_instance

private instance instCommShiftCrossHom [DerivedFunctorShiftSources]
    (A : DerivedOpenBaseChange f V) (B : DerivedOpenBaseChange f U) {q : T ⟶ V.toScheme}
    {r : T ⟶ U.toScheme} (b : CompositionData q V.ι) (c : CompositionData r U.ι) {a : T ⟶ Y}
    (hq : q ≫ V.ι = a) (hr : r ≫ U.ι = a) :
    NatTrans.CommShift (crossHom A B b c hq hr) ℤ := by
  have := NatTrans.CommShift.of_isIso (transferHom A b hq) ℤ
  unfold crossHom
  infer_instance

variable {m : ℕ} {L : Fin m → X.Modules} {R : CommRingCat.{0}}

-- The comparison of `presentations`, for a point `r` of `U` with a given image `a` in the base.
private def sideIso (O : OpenSources f L U) (r : Spec R ⟶ U.toScheme) {a : Spec R ⟶ Y}
    (h : r ≫ U.ι = a) (t : Finset (Fin m)) :
    (derivedPullback a).obj (directImage f (subsetTensor L t)) ≅
      (derivedPullback r).obj (directImage (restrictedMap f U)
        (subsetTensor (openLines f L U) t)) := by
  subst h
  exact ((O.pullbacks.composition r U.ι).comparison.app
      (directImage f (subsetTensor L t))).symm ≪≫
    (derivedPullback r).mapIso
      (O.baseChange.comparison.app
        ((DerivedCategory.singleFunctor X.Modules 0).obj (subsetTensor L t))) ≪≫
    (derivedPullback r).mapIso
      ((derivedPushforward (restrictedMap f U)).mapIso (O.tensor.derived t))

private theorem sideIso_hom (O : OpenSources f L U) (r : Spec R ⟶ U.toScheme) {a : Spec R ⟶ Y}
    (h : r ≫ U.ι = a) (t : Finset (Fin m)) :
    (sideIso O r h t).hom =
      (transferHom O.baseChange (O.pullbacks.composition r U.ι) h).app
        ((CochainComplex.singleFunctor X.Modules 0).obj (subsetTensor L t)) ≫
      (direct (restrictedMap f U) r).map (DerivedCategory.Q.map (O.tensor.single t).hom) := by
  subst h
  simp only [sideIso, transferHom, OpenSubsetPullback.derived, Iso.trans_hom, Iso.symm_hom,
    Iso.app_inv, Functor.mapIso_hom, Iso.app_hom, asIso_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.map_comp, assoc, id_comp, comp_id]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (id_comp _).symm))

variable [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]

-- The value of `presentations`, for a point `r` of `U` with a given image `a` in the base.
private def sidePresentations (O : OpenSources f L U) (r : Spec R ⟶ U.toScheme) {a : Spec R ⟶ Y}
    (h : r ≫ U.ι = a) (P : Presentations f L R a) :
    Presentations (restrictedMap f U) (openLines f L U) R r :=
  fun t ↦ ⟨(P t).complex, (P t).comparison ≪≫ sideIso O r h t⟩

end OpenSubset

/-! ### Subset tensors as complexes in one degree -/

section Single

variable {X Y : Scheme.{0}} {f : X ⟶ Y} {m : ℕ} {L : Fin m → X.Modules} {U : Y.Opens}

-- A subset tensor, as a complex in degree zero.
private abbrev subsetSingle (L : Fin m → X.Modules) (t : Finset (Fin m)) : Cochains X :=
  (CochainComplex.singleFunctor X.Modules 0).obj (subsetTensor L t)

-- The value of a comparison of the two complexes with one term `N` in degree `p`.
private theorem shifted_single {Z : Scheme.{0}} (N : Z.Modules) (p : ℤ)
    (e : ((CochainComplex.singleFunctor Z.Modules 0).obj N)⟦-p⟧ ⟶
      (CochainComplex.singleFunctor Z.Modules p).obj N) (he : HEq (e.f p) (𝟙 N)) :
    e.f p ≫ (singleObjXSelf (.up ℤ) p N).hom =
      (singleObjXIsoOfEq (.up ℤ) 0 N (p + -p) (by omega)).hom := by
  have h := (conj_eqToHom_iff_heq (e.f p) (𝟙 N)
    (show ((CochainComplex.singleFunctor Z.Modules 0).obj N).X (p + -p) = N by
      rw [add_neg_cancel]; exact single_obj_X_self (.up ℤ) 0 N)
    (single_obj_X_self (.up ℤ) p N)).mpr he
  rw [h]
  simp only [singleObjXSelf, singleObjXIsoOfEq, eqToIso.hom, eqToHom_trans, id_comp]

variable [HasDerivedPullbacks.{0}]

-- The comparison of a shifted subset tensor with its restriction to the preimage of `U`.
private def shiftedSubset (O : OpenSubsetPullback f L U) (t : Finset (Fin m)) (n : ℤ) :
    (pullC (f ⁻¹ᵁ U).ι).obj ((subsetSingle L t)⟦n⟧) ⟶
      (subsetSingle (openLines f L U) t)⟦n⟧ :=
  ((pullC (f ⁻¹ᵁ U).ι).commShiftIso n).hom.app (subsetSingle L t) ≫ (O.single t).hom⟦n⟧'

private theorem single_subset (O : OpenSubsetPullback f L U) (t : Finset (Fin m)) (n : ℤ)
    (hn : n = 0) :
    (O.single t).hom.f n ≫
        (singleObjXIsoOfEq (.up ℤ) 0 (subsetTensor (openLines f L U) t) n hn).hom =
      (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).map
        (singleObjXIsoOfEq (.up ℤ) 0 (subsetTensor L t) n hn).hom ≫ (O.subset t).hom := by
  subst hn
  have h := (conj_eqToHom_iff_heq _ _
    (congrArg (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj
      (single_obj_X_self (.up ℤ) 0 (subsetTensor L t)))
    (single_obj_X_self (.up ℤ) 0 (subsetTensor (openLines f L U) t))).mpr (O.singleAtZero t)
  rw [h]
  simp only [singleObjXIsoOfEq, eqToIso.hom, eqToHom_refl, comp_id]
  exact congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _).symm

-- The inclusion of a shifted subset tensor in the graded quotient comes from one map on `X`, for
-- all open subsets of the base.
private theorem exists_subsetSum (L : Fin m → X.Modules) (t : Finset (Fin m)) :
    ∃ v : (subsetSingle L t)⟦-subsetDegree t⟧ ⟶
      (CochainComplex.singleFunctor X.Modules (subsetDegree t)).obj
        (sumTensor L (subsetDegree t)),
      ∀ (U : Y.Opens) (O : OpenSubsetPullback f L U) (K : KoszulSubsetTerms (openLines f L U))
        (e : (subsetSingle (openLines f L U) t)⟦-subsetDegree t⟧ ⟶
          (CochainComplex.singleFunctor _ (subsetDegree t)).obj (subsetTensor (openLines f L U) t)),
        HEq (e.f (subsetDegree t)) (𝟙 (subsetTensor (openLines f L U) t)) →
        shiftedSubset O t (-subsetDegree t) ≫ e ≫
            (CochainComplex.singleFunctor _ (subsetDegree t)).map (K.inclusion t) =
          (pullC (f ⁻¹ᵁ U).ι).map v ≫ (singleTerm O K (subsetDegree t)).hom := by
  let p := subsetDegree t
  let φ : ((subsetSingle L t)⟦-p⟧).X p ⟶ sumTensor L p :=
    (singleObjXIsoOfEq (.up ℤ) 0 (subsetTensor L t) (p + -p) (by omega)).hom ≫
      biproduct.ι (fun u : GradedSubsets m p ↦ subsetTensor L u.val) ⟨t, rfl⟩
  refine ⟨mkHomToSingle φ fun i _ ↦ ?_, fun U O K e he ↦ ?_⟩
  · have h : ((subsetSingle L t)⟦-p⟧).d i p = 0 := by
      rw [CochainComplex.shiftFunctor_obj_d']
      simp
    rw [h, zero_comp]
  · apply to_single_hom_ext
    have h₁ := single_subset O t (p + -p) (by omega)
    have h₂ := shifted_single _ p e he
    have h₃ := ι_sideTerm O K t
    have h₄ := singleTerm_hom_f O K p
    have h₅ := single_map_f_self (c := .up ℤ) p (K.inclusion t)
    have h₆ : (shiftedSubset O t (-p)).f p = (O.single t).hom.f (p + -p) := id_comp _
    have h₇ (h) : ((pullC (f ⁻¹ᵁ U).ι).map (mkHomToSingle (c := .up ℤ) φ h)).f p =
        (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).map φ ≫ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).map
          (singleObjXSelf (.up ℤ) p (sumTensor L p)).inv := by
      rw [← Functor.map_comp, ← mkHomToSingle_f φ h]
      rfl
    have h₈ : (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).map
        (singleObjXSelf (.up ℤ) p (sumTensor L p)).inv ≫ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).map
          (singleObjXSelf (.up ℤ) p (sumTensor L p)).hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    have h₉ : (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).map φ ≫ (sideTerm O K p).hom =
        (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).map
          (singleObjXIsoOfEq (.up ℤ) 0 (subsetTensor L t) (p + -p) (by omega)).hom ≫
            (O.subset t).hom ≫ K.inclusion t := by
      rw [← h₃, ← assoc, ← Functor.map_comp]
    rw [comp_f, comp_f, comp_f, h₄, h₆, h₇, assoc]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) ((assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₈).trans (id_comp _)))).symm
    rw [reassoc_of% h₉, ← reassoc_of% h₁, ← reassoc_of% h₂]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h₅)

end Single

/-! ### The graded quotients over two open subsets of the base -/

section Graded

private theorem comp_chain {C : Type*} [Category* C] {x₀ x₁ x₂ x₃ x₄ x₅ y₀ y₁ y₂ : C}
    {t : x₀ ⟶ x₁} {k : x₁ ⟶ x₂} {e : x₂ ⟶ x₃} {i : x₃ ⟶ x₄} {s : x₄ ⟶ x₅} {n : x₅ ⟶ y₁}
    {s' : y₁ ⟶ y₂} {v : x₁ ⟶ x₅} {w : x₅ ⟶ x₄} {n' : x₁ ⟶ y₀} {v' : y₀ ⟶ y₁}
    (h₁ : k ≫ e ≫ i = v ≫ w) (h₂ : w ≫ s = 𝟙 _) (h₃ : v ≫ n = n' ≫ v') :
    t ≫ k ≫ e ≫ i ≫ s ≫ n ≫ s' = (t ≫ n') ≫ v' ≫ s' := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, assoc]

variable [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]

section Cross

variable {X Y : Scheme.{0}} {f : X ⟶ Y} {m : ℕ} {L : Fin m → X.Modules} {U V : Y.Opens}
  {R : CommRingCat.{0}} {q : Spec R ⟶ V.toScheme} {r : Spec R ⟶ U.toScheme}
  (ν : pullC (f ⁻¹ᵁ V).ι ⋙ DerivedCategory.Q ⋙ direct (restrictedMap f V) q ⟶
    pullC (f ⁻¹ᵁ U).ι ⋙ DerivedCategory.Q ⋙ direct (restrictedMap f U) r)

-- The map induced by `ν` and by comparisons of complexes over the two open subsets with a complex
-- on `X`.
private def crossMap {E : Cochains X} {C : Cochains (f ⁻¹ᵁ V).toScheme}
    {D : Cochains (f ⁻¹ᵁ U).toScheme} (α : C ⟶ (pullC (f ⁻¹ᵁ V).ι).obj E)
    (β : (pullC (f ⁻¹ᵁ U).ι).obj E ⟶ D) :
    (direct (restrictedMap f V) q).obj (DerivedCategory.Q.obj C) ⟶
      (direct (restrictedMap f U) r).obj (DerivedCategory.Q.obj D) :=
  (direct (restrictedMap f V) q).map (DerivedCategory.Q.map α) ≫ ν.app E ≫
    (direct (restrictedMap f U) r).map (DerivedCategory.Q.map β)

private theorem crossMap_natural {E E' : Cochains X} (g : E ⟶ E')
    {C : Cochains (f ⁻¹ᵁ V).toScheme} {D : Cochains (f ⁻¹ᵁ U).toScheme}
    (α : C ⟶ (pullC (f ⁻¹ᵁ V).ι).obj E) (β : (pullC (f ⁻¹ᵁ U).ι).obj E' ⟶ D) :
    crossMap ν (α ≫ (pullC (f ⁻¹ᵁ V).ι).map g) β =
      crossMap ν α ((pullC (f ⁻¹ᵁ U).ι).map g ≫ β) := by
  have h : (direct (restrictedMap f V) q).map (DerivedCategory.Q.map
      ((pullC (f ⁻¹ᵁ V).ι).map g)) ≫ ν.app E' = ν.app E ≫ (direct (restrictedMap f U) r).map
        (DerivedCategory.Q.map ((pullC (f ⁻¹ᵁ U).ι).map g)) := ν.naturality g
  simp only [crossMap, Functor.map_comp, assoc]
  exact congrArg (_ ≫ ·) ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (assoc _ _ _)))

variable (A : OpenSubsetPullback f L V) (B : OpenSubsetPullback f L U)

-- The comparison of the graded quotients of degree `p` over the two open subsets.
private def gradedCross (p : ℤ) (K : KoszulSubsetTerms (openLines f L V))
    (K' : KoszulSubsetTerms (openLines f L U)) :
    (direct (restrictedMap f V) q).obj (DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (f ⁻¹ᵁ V).toScheme.Modules p).obj (K.cochain.X p))) ⟶
    (direct (restrictedMap f U) r).obj (DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (f ⁻¹ᵁ U).toScheme.Modules p).obj (K'.cochain.X p))) :=
  crossMap ν (gradedMap A B K K' p) ((openAdj f U).counit.app _)

private theorem gradedCross_eq (p : ℤ) (K : KoszulSubsetTerms (openLines f L V))
    (K' : KoszulSubsetTerms (openLines f L U)) :
    gradedCross ν A B p K K' = crossMap ν (singleTerm A K p).inv (singleTerm B K' p).hom := by
  rw [gradedCross, gradedMap, crossMap_natural]
  exact congrArg (crossMap ν _) (((openAdj f U).homEquiv_counit _ _ _).symm.trans
    (Equiv.symm_apply_apply _ _))

private instance isIso_gradedCross [IsIso ν] (p : ℤ) (K : KoszulSubsetTerms (openLines f L V))
    (K' : KoszulSubsetTerms (openLines f L U)) : IsIso (gradedCross ν A B p K K') := by
  rw [gradedCross_eq, crossMap]
  infer_instance

end Cross

variable [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
  [DerivedFunctorShiftSources] {X Y : Scheme.{0}} {f : X ⟶ Y} {m : ℕ} {L : Fin m → X.Modules}
  {U V : Y.Opens} {R : CommRingCat.{0}} {a : Spec R ⟶ Y}

-- The shifted comparison of an affine presentation, before restriction to an open subset.
private def shiftedBase (P : Presentations f L R a) (t : Finset (Fin m)) (n : ℤ) :
    (derivedTilde R).obj (DerivedCategory.Q.obj ((P t).complex.cochain⟦n⟧)) ⟶
      (direct f a).obj (DerivedCategory.Q.obj ((subsetSingle L t)⟦n⟧)) :=
  (derivedTilde R).map ((DerivedCategory.Q.commShiftIso n).hom.app (P t).complex.cochain) ≫
    ((derivedTilde R).commShiftIso n).hom.app (DerivedCategory.Q.obj (P t).complex.cochain) ≫
    ((P t).comparison.hom)⟦n⟧' ≫
    ((DerivedCategory.Q ⋙ direct f a).commShiftIso n).inv.app (subsetSingle L t)

private theorem shiftedAffine_side (O : OpenSources f L U) (r : Spec R ⟶ U.toScheme)
    (h : r ≫ U.ι = a) (P : Presentations f L R a) (t : Finset (Fin m)) (p : ℤ) :
    (shiftedAffineComparison (sidePresentations O r h P t) p).hom =
      shiftedBase P t (-p) ≫
        (transferHom O.baseChange (O.pullbacks.composition r U.ι) h).app
          ((subsetSingle L t)⟦-p⟧) ≫
        (direct (restrictedMap f U) r).map
          (DerivedCategory.Q.map (shiftedSubset O.tensor t (-p))) := by
  let τ := transferHom O.baseChange (O.pullbacks.composition r U.ι) h
  let Φ := direct (restrictedMap f U) r
  have h₁ := NatTrans.shift_app τ (-p) (subsetSingle L t)
  have h₂ := ((DerivedCategory.Q ⋙ Φ).commShiftIso (-p)).inv.naturality (O.tensor.single t).hom
  have h₃ : (sidePresentations O r h P t).comparison.hom = (P t).comparison.hom ≫
      τ.app (subsetSingle L t) ≫ Φ.map (DerivedCategory.Q.map (O.tensor.single t).hom) :=
    congrArg ((P t).comparison.hom ≫ ·) (sideIso_hom O r h t)
  have h₄ : (shiftedAffineComparison (sidePresentations O r h P t) p).hom =
      (derivedTilde R).map ((DerivedCategory.Q.commShiftIso (-p)).hom.app
        (P t).complex.cochain) ≫
      ((derivedTilde R).commShiftIso (-p)).hom.app (DerivedCategory.Q.obj (P t).complex.cochain) ≫
      ((sidePresentations O r h P t).comparison.hom)⟦-p⟧' ≫
      ((DerivedCategory.Q ⋙ Φ).commShiftIso (-p)).inv.app
        (subsetSingle (openLines f L U) t) := by
    rw [Functor.commShiftIso_comp_inv_app]
    rfl
  rw [h₄, h₃, shiftedBase]
  simp only [Functor.map_comp, assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  refine (congrArg (_ ≫ ·) h₂).trans ?_
  have h₅ : ((pullC (f ⁻¹ᵁ U).ι ⋙ DerivedCategory.Q ⋙ Φ).commShiftIso (-p)).hom.app
      (subsetSingle L t) = (DerivedCategory.Q ⋙ Φ).map
        (((pullC (f ⁻¹ᵁ U).ι).commShiftIso (-p)).hom.app (subsetSingle L t)) ≫
          ((DerivedCategory.Q ⋙ Φ).commShiftIso (-p)).hom.app _ :=
    Functor.commShiftIso_comp_hom_app _ _ _ _
  rw [h₁, h₅]
  simp only [assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  have h₆ := ((DerivedCategory.Q ⋙ Φ).commShiftIso (-p)).hom_inv_id_app
    ((pullC (f ⁻¹ᵁ U).ι).obj (subsetSingle L t))
  refine (congrArg (_ ≫ ·) ((assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₆).trans (id_comp _)))).trans ?_
  exact ((DerivedCategory.Q ⋙ Φ).map_comp _ _).symm

variable (O : OpenSources f L V) (O' : OpenSources f L U) {q : Spec R ⟶ V.toScheme}
  {r : Spec R ⟶ U.toScheme} (hq : q ≫ V.ι = a) (hr : r ≫ U.ι = a) (P : Presentations f L R a)

-- The comparison over the two open subsets, for the given open sources.
private abbrev sideCross :
    pullC (f ⁻¹ᵁ V).ι ⋙ DerivedCategory.Q ⋙ direct (restrictedMap f V) q ⟶
      pullC (f ⁻¹ᵁ U).ι ⋙ DerivedCategory.Q ⋙ direct (restrictedMap f U) r :=
  crossHom O.baseChange O'.baseChange (O.pullbacks.composition q V.ι)
    (O'.pullbacks.composition r U.ι) hq hr

private theorem shifted_gradedCross (t : Finset (Fin m))
    (K : KoszulSubsetTerms (openLines f L V)) (K' : KoszulSubsetTerms (openLines f L U))
    (e : (subsetSingle (openLines f L V) t)⟦-subsetDegree t⟧ ⟶
      (CochainComplex.singleFunctor _ (subsetDegree t)).obj (subsetTensor (openLines f L V) t))
    (e' : (subsetSingle (openLines f L U) t)⟦-subsetDegree t⟧ ⟶
      (CochainComplex.singleFunctor _ (subsetDegree t)).obj (subsetTensor (openLines f L U) t))
    (he : HEq (e.f (subsetDegree t)) (𝟙 (subsetTensor (openLines f L V) t)))
    (he' : HEq (e'.f (subsetDegree t)) (𝟙 (subsetTensor (openLines f L U) t))) :
    (shiftedAffineComparison (sidePresentations O q hq P t) (subsetDegree t)).hom ≫
      (direct (restrictedMap f V) q).map (DerivedCategory.Q.map e) ≫
      (direct (restrictedMap f V) q).map (DerivedCategory.Q.map
        ((CochainComplex.singleFunctor _ (subsetDegree t)).map (K.inclusion t))) ≫
      gradedCross (sideCross O O' hq hr) O.tensor O'.tensor (subsetDegree t) K K' =
    (shiftedAffineComparison (sidePresentations O' r hr P t) (subsetDegree t)).hom ≫
      (direct (restrictedMap f U) r).map (DerivedCategory.Q.map e') ≫
      (direct (restrictedMap f U) r).map (DerivedCategory.Q.map
        ((CochainComplex.singleFunctor _ (subsetDegree t)).map (K'.inclusion t))) := by
  obtain ⟨v, hv⟩ := exists_subsetSum (f := f) L t
  have h₁ := hv V O.tensor K e he
  have h₂ := hv U O'.tensor K' e' he'
  rw [shiftedAffine_side, shiftedAffine_side]
  simp only [assoc]
  refine congrArg (_ ≫ ·) ?_
  have k₁ : (direct (restrictedMap f V) q).map (DerivedCategory.Q.map
        (shiftedSubset O.tensor t (-subsetDegree t))) ≫
      (direct (restrictedMap f V) q).map (DerivedCategory.Q.map e) ≫
      (direct (restrictedMap f V) q).map (DerivedCategory.Q.map
        ((CochainComplex.singleFunctor _ (subsetDegree t)).map (K.inclusion t))) =
      (direct (restrictedMap f V) q).map (DerivedCategory.Q.map ((pullC (f ⁻¹ᵁ V).ι).map v)) ≫
        (direct (restrictedMap f V) q).map (DerivedCategory.Q.map
          (singleTerm O.tensor K (subsetDegree t)).hom) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h₁,
      Functor.map_comp, Functor.map_comp]
  have k₂ : (direct (restrictedMap f U) r).map (DerivedCategory.Q.map
        (shiftedSubset O'.tensor t (-subsetDegree t))) ≫
      (direct (restrictedMap f U) r).map (DerivedCategory.Q.map e') ≫
      (direct (restrictedMap f U) r).map (DerivedCategory.Q.map
        ((CochainComplex.singleFunctor _ (subsetDegree t)).map (K'.inclusion t))) =
      (direct (restrictedMap f U) r).map (DerivedCategory.Q.map ((pullC (f ⁻¹ᵁ U).ι).map v)) ≫
        (direct (restrictedMap f U) r).map (DerivedCategory.Q.map
          (singleTerm O'.tensor K' (subsetDegree t)).hom) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h₂,
      Functor.map_comp, Functor.map_comp]
  rw [k₂, gradedCross_eq, crossMap]
  have k₃ : (transferHom O.baseChange (O.pullbacks.composition q V.ι) hq).app
        ((subsetSingle L t)⟦-subsetDegree t⟧) ≫
      (sideCross O O' hq hr).app ((subsetSingle L t)⟦-subsetDegree t⟧) =
      (transferHom O'.baseChange (O'.pullbacks.composition r U.ι) hr).app
        ((subsetSingle L t)⟦-subsetDegree t⟧) := by
    rw [← NatTrans.comp_app, sideCross, crossHom, IsIso.hom_inv_id_assoc]
  have k₄ : (direct (restrictedMap f V) q).map (DerivedCategory.Q.map
      ((pullC (f ⁻¹ᵁ V).ι).map v)) ≫ (sideCross O O' hq hr).app _ =
      (sideCross O O' hq hr).app _ ≫ (direct (restrictedMap f U) r).map
        (DerivedCategory.Q.map ((pullC (f ⁻¹ᵁ U).ι).map v)) :=
    (sideCross O O' hq hr).naturality v
  have k₅ : (direct (restrictedMap f V) q).map (DerivedCategory.Q.map
        (singleTerm O.tensor K (subsetDegree t)).hom) ≫
      (direct (restrictedMap f V) q).map (DerivedCategory.Q.map
        (singleTerm O.tensor K (subsetDegree t)).inv) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  rw [← k₃]
  exact comp_chain k₁ k₅ k₄

end Graded

/-! ### The steps of the filtration over two open subsets of the base -/

section Split

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]

-- An additive functor preserves degreewise split short complexes.
private theorem split_map (F : C ⥤ D) [F.Additive] {S : ShortComplex (CochainComplex C ℤ)}
    (h : ∀ n, Nonempty (S.map (eval C (.up ℤ) n)).Splitting) (n : ℤ) :
    Nonempty ((S.map (F.mapHomologicalComplex (.up ℤ))).map (eval D (.up ℤ) n)).Splitting :=
  (h n).map fun s ↦ s.map F

-- A degreewise split short complex of complexes is short exact.
private theorem shortExact_of_split {S : ShortComplex (CochainComplex C ℤ)}
    (h : ∀ n, Nonempty (S.map (eval C (.up ℤ) n)).Splitting) : S.ShortExact :=
  (shortExact_iff_degreewise_shortExact _).mpr fun n ↦ (h n).some.shortExact

end Split

variable [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]

section Filtration

variable {Z Y : Scheme.{0}} {f : Z ⟶ Y} {m : ℕ} {N : Fin m → Z.Modules}
  {s : ∀ i : Fin m, Γ(N i, ⊤)} {K : FullSectionKoszul N s} {R : CommRingCat.{0}}
  {a : Spec R ⟶ Y} {P : Presentations f N R a} {M : TotalTermModel R (fun t ↦ (P t).complex)}
  (S : FilteredKoszulSource f N s K R a P M) (p : ℤ)

-- The short complex of two consecutive steps of the filtration and their quotient.
private abbrev sheafStep : ShortComplex (Cochains Z) :=
  ShortComplex.mk (S.sheafInclusion p) (S.sheafQuotient p) (S.sheaf_zero p)

-- This short complex is degreewise split.
private theorem split_sheafStep (n : ℤ) :
    Nonempty ((sheafStep S p).map (eval _ (.up ℤ) n)).Splitting := by
  have h := (shortExact_iff_degreewise_shortExact _).mp (S.sheafExact p) n
  by_cases hn : n = p
  · have h₁ : IsZero ((sheafStep S p).map (eval _ (.up ℤ) n)).X₁ :=
      S.sheafZero (p + 1) n (by omega)
    exact ⟨.ofIsZeroOfIsIso _ h₁ (h.isIso_g_iff.mpr h₁)⟩
  · have h₃ : IsZero ((sheafStep S p).map (eval _ (.up ℤ) n)).X₃ :=
      isZero_single_obj_X (.up ℤ) p _ n hn
    exact ⟨.ofIsIsoOfIsZero _ (h.isIso_f_iff.mpr h₃) h₃⟩

-- The triangle comparison of a filtered Koszul source, for any shift structures.
private theorem exists_triangle [σ : DerivedFunctorShiftSources] :
    ∃ e : (derivedTilde R).mapTriangle.obj (triangleOfSES (S.coefficientExact p)) ≅
      (direct f a).mapTriangle.obj (triangleOfSES (S.sheafExact p)),
      e.hom.hom₁ = (S.comparison (p + 1)).hom ∧ e.hom.hom₂ = (S.comparison p).hom ∧
        e.hom.hom₃ = (S.gradedComparison p).hom := by
  obtain rfl : σ = S.shifts := σ.unique S.shifts
  exact ⟨S.triangle p, S.triangle_first p, S.triangle_middle p, S.triangle_last p⟩

-- The graded normalization of a filtered Koszul source, for any shift structures.
private theorem graded_normalized [σ : DerivedFunctorShiftSources] (t : Finset (Fin m)) :
    (derivedTilde R).map (DerivedCategory.Q.map (S.originalInclusion t)) ≫
      (S.gradedComparison (subsetDegree t)).hom =
    (shiftedAffineComparison (P t) (subsetDegree t)).hom ≫
      (direct f a).map (DerivedCategory.Q.map (S.originalSingle t).hom) ≫
      (direct f a).map ((DerivedCategory.singleFunctor Z.Modules (subsetDegree t)).map
        (K.toKoszulSubsetTerms.inclusion t)) := by
  obtain rfl : σ = S.shifts := σ.unique S.shifts
  exact S.graded_normalized t

private theorem distinguished [DerivedFunctorShiftSources] :
    (direct f a).mapTriangle.obj (triangleOfSES (S.sheafExact p)) ∈
      distTriang (FourierMukai.D (Spec R)) := by
  obtain ⟨e, -⟩ := exists_triangle S p
  have : (derivedTilde R).IsTriangulated :=
    inferInstanceAs (tilde.functor R).mapDerivedCategory.IsTriangulated
  exact isomorphic_distinguished _ ((derivedTilde R).map_distinguished
    _ (triangleOfSES_distinguished (S.coefficientExact p))) _ e.symm

-- No subset has positive degree, so the positive steps of the filtration vanish.
private theorem isZero_coefficient (hp : 1 ≤ p) (i : ℤ) :
    IsZero ((S.coefficient p).complex.cochain.X i) := by
  rw [(S.coefficient p).terms i]
  have h (t : Finset (Fin m)) : ¬ p ≤ subsetDegree t := by
    have := t.card_le_univ
    rw [Fintype.card_fin] at this
    unfold subsetDegree
    omega
  simp only [h, decide_false, List.filter_false]
  have : Subsingleton (sumTerms R (fun t ↦ (P t).complex) i []) :=
    inferInstanceAs (Subsingleton PUnit)
  exact ModuleCat.isZero_of_subsingleton _

-- The derived direct images of the positive steps of the filtration vanish.
private theorem isZero_direct (hp : 1 ≤ p) :
    IsZero ((direct f a).obj (DerivedCategory.Q.obj (S.sheaf p))) := by
  have h : IsZero (S.coefficient p).complex.cochain := by
    rw [IsZero.iff_id_eq_zero]
    ext i : 1
    exact (isZero_coefficient S p hp i).eq_of_src _ _
  have := Functor.additive_of_iso (derivedTildeFactors R).symm
  exact ((DerivedCategory.Q ⋙ derivedTilde R).map_isZero h).of_iso (S.comparison p).symm

end Filtration

section Tails

variable {X Y : Scheme.{0}} {f : X ⟶ Y} {m : ℕ} {L : Fin m → X.Modules} {U V : Y.Opens}
  {R : CommRingCat.{0}} {q : Spec R ⟶ V.toScheme} {r : Spec R ⟶ U.toScheme}
  (ν : pullC (f ⁻¹ᵁ V).ι ⋙ DerivedCategory.Q ⋙ direct (restrictedMap f V) q ⟶
    pullC (f ⁻¹ᵁ U).ι ⋙ DerivedCategory.Q ⋙ direct (restrictedMap f U) r)
  (A : OpenSubsetPullback f L V) (B : OpenSubsetPullback f L U) {σ : ∀ i, Γ(L i, ⊤)}
  {a : ∀ i, Γ(openLines f L V i, ⊤)} {b : ∀ i, Γ(openLines f L U i, ⊤)}
  (ha : ∀ i, a i = localPullbackSection (f ⁻¹ᵁ V).ι (L i) ⊤ ⊤ le_rfl (σ i))
  (hb : ∀ i, b i = localPullbackSection (f ⁻¹ᵁ U).ι (L i) ⊤ ⊤ le_rfl (σ i))
  {K : FullSectionKoszul (openLines f L V) a} {K' : FullSectionKoszul (openLines f L U) b}
  {P : Presentations (restrictedMap f V) (openLines f L V) R q}
  {Q : Presentations (restrictedMap f U) (openLines f L U) R r}
  {M : TotalTermModel R (fun t ↦ (P t).complex)} {M' : TotalTermModel R (fun t ↦ (Q t).complex)}
  (T : FilteredKoszulSource (restrictedMap f V) (openLines f L V) a K R q P M)
  (S : FilteredKoszulSource (restrictedMap f U) (openLines f L U) b K' R r Q M') (p : ℤ)

-- The comparison of the steps `p` of the filtrations over the two open subsets.
private def tailCross :
    (direct (restrictedMap f V) q).obj (DerivedCategory.Q.obj (T.sheaf p)) ⟶
      (direct (restrictedMap f U) r).obj (DerivedCategory.Q.obj (S.sheaf p)) :=
  crossMap ν (tailMap A B ha hb T S p) ((openAdj f U).counit.app (S.sheaf p))

-- These comparisons form a morphism between the triangles of the two filtrations.
private theorem exists_triangleCross [DerivedFunctorShiftSources] [NatTrans.CommShift ν ℤ] :
    ∃ w : (direct (restrictedMap f V) q).mapTriangle.obj (triangleOfSES (T.sheafExact p)) ⟶
      (direct (restrictedMap f U) r).mapTriangle.obj (triangleOfSES (S.sheafExact p)),
      w.hom₁ = tailCross ν A B ha hb T S (p + 1) ∧ w.hom₂ = tailCross ν A B ha hb T S p ∧
        w.hom₃ = gradedCross ν A B p K.toKoszulSubsetTerms K'.toKoszulSubsetTerms := by
  let E := (sheafStep S p).map (pushC (f ⁻¹ᵁ U).ι)
  have hE := split_map (Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι) (split_sheafStep S p)
  have hV : (E.map (pullC (f ⁻¹ᵁ V).ι)).ShortExact := shortExact_of_split (split_map _ hE)
  have hU : (E.map (pullC (f ⁻¹ᵁ U).ι)).ShortExact := shortExact_of_split (split_map _ hE)
  let φ : sheafStep T p ⟶ E.map (pullC (f ⁻¹ᵁ V).ι) :=
    ⟨tailMap A B ha hb T S (p + 1), tailMap A B ha hb T S p,
      gradedMap A B K.toKoszulSubsetTerms K'.toKoszulSubsetTerms p,
      tailMap_inclusion A B ha hb T S p, tailMap_quotient A B ha hb T S p⟩
  let ψ : E.map (pullC (f ⁻¹ᵁ U).ι) ⟶ sheafStep S p :=
    ⟨(openAdj f U).counit.app _, (openAdj f U).counit.app _, (openAdj f U).counit.app _,
      ((openAdj f U).counit.naturality (S.sheafInclusion p)).symm,
      ((openAdj f U).counit.naturality (S.sheafQuotient p)).symm⟩
  exact ⟨(direct (restrictedMap f V) q).mapTriangle.map (triangleOfSES.map (T.sheafExact p) hV φ) ≫
    boundaryMap ν hV hU ≫
    (direct (restrictedMap f U) r).mapTriangle.map (triangleOfSES.map hU (S.sheafExact p) ψ),
    rfl, rfl, rfl⟩

private theorem isIso_tailCross [DerivedFunctorShiftSources] [NatTrans.CommShift ν ℤ] [IsIso ν] :
    IsIso (tailCross ν A B ha hb T S p) := by
  have h (k : ℕ) : ∀ p : ℤ, 1 - (k : ℤ) ≤ p → IsIso (tailCross ν A B ha hb T S p) := by
    induction k with
    | zero =>
      intro p hp
      exact ⟨0, (isZero_direct T p (by omega)).eq_of_src _ _,
        (isZero_direct S p (by omega)).eq_of_src _ _⟩
    | succ k ih =>
      intro p hp
      obtain ⟨w, h₁, h₂, h₃⟩ := exists_triangleCross ν A B ha hb T S p
      rw [← h₂]
      refine isIso₂_of_isIso₁₃ w (distinguished T p) (distinguished S p) ?_ ?_
      · rw [h₁]
        exact ih (p + 1) (by push_cast at hp; omega)
      · rw [h₃]
        infer_instance
  exact h (1 - p).toNat p (by omega)

end Tails

/-! ### Filtered Koszul sources over two open subsets of the base -/

section Filtered

variable {X Y : Scheme.{0}} {f : X ⟶ Y} {m : ℕ} {L : Fin m → X.Modules} {U V : Y.Opens}
  (O : OpenSources f L V) (O' : OpenSources f L U) {σ : ∀ i, Γ(L i, ⊤)}
  {α : ∀ i, Γ(openLines f L V i, ⊤)} {β : ∀ i, Γ(openLines f L U i, ⊤)}
  (hα : ∀ i, α i = localPullbackSection (f ⁻¹ᵁ V).ι (L i) ⊤ ⊤ le_rfl (σ i))
  (hβ : ∀ i, β i = localPullbackSection (f ⁻¹ᵁ U).ι (L i) ⊤ ⊤ le_rfl (σ i))
  {A : FullSectionKoszul (openLines f L V) α} {B : FullSectionKoszul (openLines f L U) β}

section Move

variable {R : CommRingCat.{0}} {a : Spec R ⟶ Y} {q : Spec R ⟶ V.toScheme}
  {r : Spec R ⟶ U.toScheme} (hq : q ≫ V.ι = a) (hr : r ≫ U.ι = a) (P : Presentations f L R a)
  {M M' : TotalTermModel R (fun t ↦ (P t).complex)}
  (T : FilteredKoszulSource (restrictedMap f V) (openLines f L V) α A R q
    (sidePresentations O q hq P) M)
  (S : FilteredKoszulSource (restrictedMap f U) (openLines f L U) β B R r
    (sidePresentations O' r hr P) M')

private theorem exists_triangleIso [DerivedFunctorShiftSources] (p : ℤ) :
    ∃ e : (derivedTilde R).mapTriangle.obj (triangleOfSES (T.coefficientExact p)) ≅
      (direct (restrictedMap f U) r).mapTriangle.obj (triangleOfSES (S.sheafExact p)),
      e.hom.hom₁ = (T.comparison (p + 1)).hom ≫
        tailCross (sideCross O O' hq hr) O.tensor O'.tensor hα hβ T S (p + 1) ∧
      e.hom.hom₂ = (T.comparison p).hom ≫
        tailCross (sideCross O O' hq hr) O.tensor O'.tensor hα hβ T S p ∧
      e.hom.hom₃ = (T.gradedComparison p).hom ≫
        gradedCross (sideCross O O' hq hr) O.tensor O'.tensor p A.toKoszulSubsetTerms
          B.toKoszulSubsetTerms := by
  obtain ⟨e, h₁, h₂, h₃⟩ := exists_triangle T p
  obtain ⟨w, k₁, k₂, k₃⟩ := exists_triangleCross (sideCross O O' hq hr) O.tensor O'.tensor hα hβ
    T S p
  have i₁ : IsIso w.hom₁ := by
    rw [k₁]
    exact isIso_tailCross (sideCross O O' hq hr) O.tensor O'.tensor hα hβ T S (p + 1)
  have i₂ : IsIso w.hom₂ := by
    rw [k₂]
    exact isIso_tailCross (sideCross O O' hq hr) O.tensor O'.tensor hα hβ T S p
  have i₃ : IsIso w.hom₃ := by
    rw [k₃]
    infer_instance
  have := Triangle.isIso_of_isIsos w i₁ i₂ i₃
  refine ⟨e ≪≫ asIso w, ?_, ?_, ?_⟩
  · rw [← h₁, ← k₁]
    rfl
  · rw [← h₂, ← k₂]
    rfl
  · rw [← h₃, ← k₃]
    rfl

-- The filtered source over `U` with the coefficient complexes of a source over `V`.
private def moveFiltered : FilteredKoszulSource (restrictedMap f U) (openLines f L U) β B R r
    (sidePresentations O' r hr P) M :=
  letI := S.shifts
  { shifts := S.shifts
    coefficient := T.coefficient
    gradedCoefficient := T.gradedCoefficient
    fullCoefficient := T.fullCoefficient
    coefficientInFull := T.coefficientInFull
    coefficientInFull_normalized := T.coefficientInFull_normalized
    inclusion := T.inclusion
    inclusion_normalized := T.inclusion_normalized
    quotient := T.quotient
    quotient_normalized := T.quotient_normalized
    coefficient_zero := T.coefficient_zero
    coefficientExact := T.coefficientExact
    sheaf := S.sheaf
    fullSheaf := S.fullSheaf
    sheafTerms := S.sheafTerms
    sheafZero := S.sheafZero
    sheafInFull := S.sheafInFull
    sheafInFull_normalized := S.sheafInFull_normalized
    sheafInclusion := S.sheafInclusion
    sheafInclusion_normalized := S.sheafInclusion_normalized
    sheafQuotient := S.sheafQuotient
    sheafQuotient_normalized := S.sheafQuotient_normalized
    sheaf_zero := S.sheaf_zero
    sheafExact := S.sheafExact
    originalInclusion := T.originalInclusion
    originalInclusion_normalized := T.originalInclusion_normalized
    originalSingle := S.originalSingle
    originalSingle_normalized := S.originalSingle_normalized
    comparison p :=
      haveI := isIso_tailCross (sideCross O O' hq hr) O.tensor O'.tensor hα hβ T S p
      T.comparison p ≪≫ asIso (tailCross (sideCross O O' hq hr) O.tensor O'.tensor hα hβ T S p)
    gradedComparison p := T.gradedComparison p ≪≫ asIso (gradedCross (sideCross O O' hq hr)
      O.tensor O'.tensor p A.toKoszulSubsetTerms B.toKoszulSubsetTerms)
    graded_normalized t := by
      have h := graded_normalized T t
      have k := shifted_gradedCross O O' hq hr P t A.toKoszulSubsetTerms B.toKoszulSubsetTerms
        (T.originalSingle t).hom (S.originalSingle t).hom (T.originalSingle_normalized t)
        (S.originalSingle_normalized t)
      rw [Iso.trans_hom, ← assoc]
      refine (congrArg (· ≫ _) h).trans ?_
      simp only [assoc]
      exact k
    triangle p := (exists_triangleIso O O' hα hβ hq hr P T S p).choose
    triangle_first p := (exists_triangleIso O O' hα hβ hq hr P T S p).choose_spec.1
    triangle_middle p := (exists_triangleIso O O' hα hβ hq hr P T S p).choose_spec.2.1
    triangle_last p := (exists_triangleIso O O' hα hβ hq hr P T S p).choose_spec.2.2 }

end Move

variable [HasDerivedScalarExtensions.{0}]
  [∀ R : CommRingCat.{0}, BoundedProjectiveDeterminants.ProjectiveSources R]
  {I : GlobalBoundedDeterminantModels.DeterminantSources}
  {P : ∀ (R : CommRingCat.{0}) (a : Spec R ⟶ Y), Presentations f L R a}

-- A Koszul source over an open subset, with the image of its point in the base replaced by an
-- equal point.
private theorem exists_side {R : CommRingCat.{0}} {q : Spec R ⟶ V.toScheme} {a : Spec R ⟶ Y}
    (h : q ≫ V.ι = a)
    (T : FullKoszulAffineSource (restrictedMap f V) (openLines f L V) α A R q
      (presentations O P R q))
    (C : CanonicalEvaluation I (fun t ↦ (presentations O P R q t).complex) T.complex
      T.toTotalTermModel.assembly) :
    ∃ (T' : FullKoszulAffineSource (restrictedMap f V) (openLines f L V) α A R q
        (sidePresentations O q h (P R a)))
      (C' : CanonicalEvaluation I (fun t ↦ (P R a t).complex) T'.complex
        T'.toTotalTermModel.assembly), HEq C'.value C.value := by
  subst h
  exact ⟨T, C, HEq.rfl⟩

include hα hβ in
-- At a common field point, the canonical evaluations over the two open subsets agree.
private theorem value_heq {K : Type} [Field K] {q : Spec (.of K) ⟶ V.toScheme}
    {r : Spec (.of K) ⟶ U.toScheme} {a : Spec (.of K) ⟶ Y} (hq : q ≫ V.ι = a) (hr : r ≫ U.ι = a)
    (T : FullKoszulAffineSource (restrictedMap f V) (openLines f L V) α A (.of K) q
      (presentations O P (.of K) q))
    (C : CanonicalEvaluation I (fun t ↦ (presentations O P (.of K) q t).complex) T.complex
      T.toTotalTermModel.assembly)
    (S : FullKoszulAffineSource (restrictedMap f U) (openLines f L U) β B (.of K) r
      (presentations O' P (.of K) r))
    (D : CanonicalEvaluation I (fun t ↦ (presentations O' P (.of K) r t).complex) S.complex
      S.toTotalTermModel.assembly) : HEq C.value D.value := by
  obtain ⟨T', C', hC⟩ := exists_side O hq T C
  obtain ⟨S', D', hD⟩ := exists_side O' hr S D
  obtain ⟨e, he⟩ := (moveFiltered O O' hα hβ hq hr _ T'.filtered S'.filtered).comparison_det_one
    S'.filtered
  have h : C'.value = D'.value := C'.value_eq_of_det_one D' T'.acyclic e he
  exact hC.symm.trans ((heq_of_eq h).trans hD)

end Filtered

end Transfer

/-! ### Sections of a line bundle and field points of an open subset -/

section Detection

open CategoryTheory _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry
open _root_.AlgebraicGeometry.LineSectionBaseChange CoherentCurveLinearSeries GenericSectionMaps
open MarkedHomEvaluationDifferentials (pb_eq)
open ModuleTensorPullbackSections (localPullbackOn)

set_option backward.isDefEq.respectTransparency false

-- Sections of a line bundle on an integral scheme agree if their pullbacks agree at the field
-- points of a nonempty open subset.
private theorem section_ext_open {Y : Scheme.{0}} [IsIntegral Y] {M : Y.Modules}
    (hM : IsLineBundle M) (W : Y.Opens) [hW : Nonempty W] {s t : Γ(M, ⊤)}
    (h : ∀ (K : Type) [Field K] (g : Spec (.of K) ⟶ W.toScheme),
      localPullbackSection (g ≫ W.ι) M ⊤ ⊤ le_rfl s =
        localPullbackSection (g ≫ W.ι) M ⊤ ⊤ le_rfl t) : s = t := by
  have : Nonempty W.toScheme := hW
  have := isIntegral_of_isOpenImmersion W.ι
  have h₁ : localPullbackOn W.ι M ⊤ ⊤ le_rfl s = localPullbackOn W.ι M ⊤ ⊤ le_rfl t := by
    refine localPullbackSection_ext_field (Y := W.toScheme)
      (M := (Scheme.Modules.pullback W.ι).obj M) (hM.pullback W.ι) fun K _ g ↦ ?_
    have k (u : Γ(M, ⊤)) : ((Scheme.Modules.pullbackComp g W.ι).inv.app M).app ⊤
        (localPullbackSection (g ≫ W.ι) M ⊤ ⊤ le_rfl u) =
          localPullbackSection g ((Scheme.Modules.pullback W.ι).obj M) ⊤ ⊤ le_rfl
            (localPullbackOn W.ι M ⊤ ⊤ le_rfl u) := by
      rw [pb_eq, pb_eq]
      exact pull_comp W.ι g M le_rfl le_rfl u
    exact (k s).symm.trans ((congrArg _ (h K g)).trans (k t))
  have h₂ : M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s =
      M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op t := by
    have r (u : Γ(M, ⊤)) := pull_res W.ι M (le_top : W ≤ ⊤) (le_refl ⊤) le_rfl (by simp) u
    apply (bijective_open M W).injective
    rw [← r, ← r, h₁]
  obtain ⟨w, hw⟩ := hW
  rw [← sub_eq_zero]
  refine Scheme.Modules.eq_zero_of_germ_eq_zero
    ((CurveVectorBundles.isVectorBundle_one_iff M).mpr hM) (s - t) (x := w) trivial ?_
  rw [map_sub, sub_eq_zero, ← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE le_top) w hw s,
    ← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE le_top) w hw t, h₂]

end Detection

end WantedExt.AlgebraicGeometry.DeligneCubicalModels

end

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.DeligneCubicalModels

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries RelativeDeterminantPairings GlobalBoundedDeterminantModels
open DeligneSymbolModels DeligneCubicalModels OpenDeligneSymbolSources CanonicalKoszulDeterminants

variable [FourierMukai.HasDerivedPullbacks.{0}] [FourierMukai.HasDerivedPushforwards.{0}]
  [AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
  [∀ R : CommRingCat.{0}, BoundedProjectiveDeterminants.ProjectiveSources R]

set_option linter.concreteInstances false in
-- The affine normalization, for a chart of the dense open subset with a given image in the base.
private theorem exists_affine_value {X Y : Scheme.{0}} {I : DeterminantSources} {f : X ⟶ Y}
    {n : ℕ} {L : Fin (n + 1) → X.Modules}
    {P : ∀ (R : CommRingCat.{0}) (a : Spec R ⟶ Y), Presentations f L R a}
    {D : DeligneLine I f n L P} {s : StrongRegularTuple f n L}
    (S : CanonicalRegularSection I f n L P D s) {R : CommRingCat.{0}}
    (r : Spec R ⟶ S.generatorDomain.toScheme) {a : Spec R ⟶ Y} (h : r ≫ S.generatorDomain.ι = a) :
    ∃ v : localPairing (P R a), HEq v (S.generator.canonical R r).value ∧
      (D.affine R a).hom.app ⊤
        (GenericSectionMaps.localPullbackSection a D.line ⊤ ⊤ le_rfl S.sectionValue) =
        (tilde.isoTop (R := R) (localPairing (P R a))).hom v := by
  subst h
  exact ⟨_, HEq.rfl, S.affineNormalized R r⟩

-- The promoted statement retains the concrete instance binders and the spacing of the wanted
-- declaration.
set_option linter.concreteInstances false in
set_option linter.style.whitespace false in
/-- The full source regular section is independent on the original normal integral base. -/
public theorem regularSection_independent {X Y : Scheme.{0}} (I : DeterminantSources)
    (f : X ⟶ Y) (n : ℕ) (scope : FiniteTorRelativeScope f n) (L : Fin (n+1) → X.Modules)
    (P : ∀ (R : CommRingCat.{0}) (a : Spec R ⟶ Y), Presentations f L R a)
    (D : DeligneLine I f n L P) (s : StrongRegularTuple f n L)
    (S T : CanonicalRegularSection I f n L P D s) : S.sectionValue = T.sectionValue := by
  have := scope.targetIntegral
  let W := S.generatorDomain ⊓ T.generatorDomain
  have : Nonempty W := by
    obtain ⟨y, hy⟩ := (S.dense.inter_of_isOpen_left T.dense S.generatorDomain.isOpen).nonempty
    exact ⟨⟨y, hy⟩⟩
  apply section_ext_open D.isLine W
  intro K _ g
  have hr : (g ≫ Y.homOfLE (inf_le_left : W ≤ S.generatorDomain)) ≫ S.generatorDomain.ι =
      g ≫ W.ι := by rw [Category.assoc, Scheme.homOfLE_ι]
  have hq : (g ≫ Y.homOfLE (inf_le_right : W ≤ T.generatorDomain)) ≫ T.generatorDomain.ι =
      g ≫ W.ι := by rw [Category.assoc, Scheme.homOfLE_ι]
  obtain ⟨u, hu, eu⟩ := exists_affine_value S _ hr
  obtain ⟨v, hv, ev⟩ := exists_affine_value T _ hq
  have h := value_heq T.openSource S.openSource T.sectionSource S.sectionSource hq hr
    (T.generator.total _ _) (T.generator.canonical _ _) (S.generator.total _ _)
    (S.generator.canonical _ _)
  have huv : u = v := eq_of_heq (hu.trans (h.symm.trans hv.symm))
  subst huv
  have hleft : Function.LeftInverse ((D.affine (.of K) (g ≫ W.ι)).inv.app ⊤)
      ((D.affine (.of K) (g ≫ W.ι)).hom.app ⊤) :=
    fun x ↦ congrArg (fun k ↦ k.app ⊤ x) (D.affine (.of K) (g ≫ W.ι)).hom_inv_id
  exact hleft.injective (eu.trans ev.symm)

end WantedExt.AlgebraicGeometry.DeligneCubicalModels
