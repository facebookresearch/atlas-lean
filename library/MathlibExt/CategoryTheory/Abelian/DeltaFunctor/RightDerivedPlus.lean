/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle
public import MathlibExt.CategoryTheory.Abelian.DeltaFunctor.Effaceable
public import MathlibExt.HomologicalAlgebra.RightDerivedCohomology
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# The δ-functor of a bounded-below right derived functor

Let `F : C ⥤ D` be an additive functor between abelian categories, where `C` has enough injective
objects, and let `RF` be its right derived functor on the bounded-below derived category of `C`.

## Main definitions

* `CategoryTheory.Functor.derivedH F n`: the functor `X ↦ H⁰(RF(X[n]))` on `C`, for an
  integer `n`.
* `CategoryTheory.Functor.derivedDeltaFunctor F`: the functors `derivedH F n`, for natural
  numbers `n`, with the connecting morphisms of the distinguished triangles of short exact
  sequences, as a cohomological δ-functor.

## Main results

* `CategoryTheory.Functor.isZero_derivedH_of_neg`: `derivedH F n` vanishes for `n < 0`.
* `CategoryTheory.Functor.derivedHIsoRightDerived`: `derivedH F n` agrees on objects with the
  `n`-th right derived functor of `F`, for a natural number `n`.
* `CategoryTheory.Functor.derivedDeltaFunctor_isEffaceable`: the δ-functor is effaceable in
  positive degrees.
* `CategoryTheory.Functor.derivedDeltaFunctorZeroIso`: its term of degree zero is `F`, if `F` is
  left exact.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Pretriangulated DerivedCategory

universe v₁ v₂ u₁ u₂ w₁ w₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]

namespace DerivedCategory.Plus

/-- The connecting morphism of a short exact sequence, in the bounded-below derived category. -/
def singleδ (S : ShortComplex.ShortExactSequences C) :
    (singleFunctor C 0).obj S.obj.X₃ ⟶
      ((singleFunctor C 0).obj S.obj.X₁)⟦(1 : ℤ)⟧ :=
  (ι (C := C)).preimage
    ((show (DerivedCategory.singleFunctor C 0).obj S.obj.X₃ ⟶
        ((DerivedCategory.singleFunctor C 0).obj S.obj.X₁)⟦(1 : ℤ)⟧ from S.property.singleδ) ≫
      ((ι (C := C)).commShiftIso (1 : ℤ)).inv.app
        ((singleFunctor C 0).obj S.obj.X₁))

private theorem ι_map_singleδ (S : ShortComplex.ShortExactSequences C) :
    (ι (C := C)).map (singleδ S) ≫
      ((ι (C := C)).commShiftIso (1 : ℤ)).hom.app
        ((singleFunctor C 0).obj S.obj.X₁) = S.property.singleδ := by
  rw [singleδ, Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

/-- The triangle of a short exact sequence, in the bounded-below derived category. -/
def singleTriangle (S : ShortComplex.ShortExactSequences C) :
    Triangle (Plus C) :=
  Triangle.mk ((singleFunctor C 0).map S.obj.f)
    ((singleFunctor C 0).map S.obj.g) (singleδ S)

private theorem singleTriangle_distinguished (S : ShortComplex.ShortExactSequences C) :
    singleTriangle S ∈ distTriang (Plus C) := by
  change (ι (C := C)).mapTriangle.obj (singleTriangle S) ∈
    distTriang (DerivedCategory C)
  refine isomorphic_distinguished _ S.property.singleTriangle_distinguished _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · dsimp [singleTriangle]
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    exact ι_map_singleδ S

/-- In the bounded-below derived category, the connecting morphism `X₃[0] ⟶ X₁[0][1]` of a short
exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` is natural in the short exact sequence. -/
theorem singleδ_naturality {S S' : ShortComplex.ShortExactSequences C} (f : S ⟶ S') :
    (singleFunctor C 0).map f.hom.τ₃ ≫ singleδ S' =
      singleδ S ≫ ((singleFunctor C 0).map f.hom.τ₁)⟦(1 : ℤ)⟧' := by
  apply (ι (C := C)).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  rw [← cancel_mono (((ι (C := C)).commShiftIso (1 : ℤ)).hom.app
        ((singleFunctor C 0).obj S'.obj.X₁))]
  rw [Category.assoc, ι_map_singleδ, Category.assoc]
  have h := ((ι (C := C)).commShiftIso (1 : ℤ)).hom.naturality
    ((singleFunctor C 0).map f.hom.τ₁)
  have h' := (ShortComplex.ShortExact.singleTriangle.map S.property S'.property f.hom).comm₃
  refine Eq.trans ?_ (congrArg (fun k => (ι (C := C)).map (singleδ S) ≫ k)
    h.symm)
  rw [← Category.assoc, ι_map_singleδ]
  exact h'.symm

/-- The morphism of triangles induced by a morphism of short exact sequences. -/
def singleTriangleMap {S S' : ShortComplex.ShortExactSequences C} (f : S ⟶ S') :
    singleTriangle S ⟶ singleTriangle S' where
  hom₁ := (singleFunctor C 0).map f.hom.τ₁
  hom₂ := (singleFunctor C 0).map f.hom.τ₂
  hom₃ := (singleFunctor C 0).map f.hom.τ₃
  comm₁ := by
    simp only [singleTriangle, Triangle.mk_mor₁]
    rw [← Functor.map_comp, ← Functor.map_comp, f.hom.comm₁₂]
  comm₂ := by
    simp only [singleTriangle, Triangle.mk_mor₂]
    rw [← Functor.map_comp, ← Functor.map_comp, f.hom.comm₂₃]
  comm₃ := (singleδ_naturality f).symm

end DerivedCategory.Plus

namespace CategoryTheory.Functor

variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The functor `K ↦ H⁰(RF(K))` on the bounded-below derived category. -/
abbrev derivedHZero : DerivedCategory.Plus C ⥤ D :=
  (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι) ⋙ DerivedCategory.homologyFunctor D 0

private instance derivedHZero_isHomological : (derivedHZero F).IsHomological := by
  unfold derivedHZero
  infer_instance

/-- The functor `X ↦ H⁰(RF(X[n]))` on `C`, for an integer `n`. -/
def derivedH (n : ℤ) : C ⥤ D :=
  DerivedCategory.Plus.singleFunctor C 0 ⋙ shiftFunctor (DerivedCategory.Plus C) n ⋙
    derivedHZero F

/-- The functor `X ↦ H⁰(RF(X[n]))` is additive, for every integer `n`. -/
instance derivedH_additive (n : ℤ) : (derivedH F n).Additive := by
  unfold derivedH
  infer_instance

/-- The tautological shift sequence of `derivedHZero F`. -/
@[implicit_reducible]
def derivedHZeroShift : (derivedHZero F).ShiftSequence ℤ :=
  Functor.ShiftSequence.tautological _ _

/-- The connecting morphism `H⁰(RF(X₃[n])) ⟶ H⁰(RF(X₁[n + 1]))` of a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`. -/
def derivedHδ (n : ℤ) (S : ShortComplex.ShortExactSequences C) :
    (derivedH F n).obj S.obj.X₃ ⟶ (derivedH F (n + 1)).obj S.obj.X₁ :=
  letI := derivedHZeroShift F
  (derivedHZero F).homologySequenceδ (Plus.singleTriangle S) n (n + 1) rfl

/-! ### Degree zero -/

omit [HasDerivedCategory C] [EnoughInjectives C] in
variable (C) in
/-- An object as a bounded-below cochain complex in degree zero. -/
def plusSingleComplex : C ⥤ CochainComplex.Plus C :=
  ObjectProperty.lift _ (CochainComplex.singleFunctor C 0) (fun _ => ⟨0, inferInstance⟩)

/-- The comparison of `F(X)[0]` with `F` applied to the complex `X[0]`. -/
def plusSingleIso : F ⋙ plusSingleComplex D ≅ plusSingleComplex C ⋙ F.mapCochainComplexPlus :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).symm.app X))
    (fun {X Y} f => by
      apply ObjectProperty.hom_ext
      exact (HomologicalComplex.singleMapHomologicalComplex F
        (ComplexShape.up ℤ) 0).inv.naturality f)

/-- The canonical morphism `F(X)[0] ⟶ RF(X[0])`, natural in `X`. -/
def plusSingleUnit : F ⋙ DerivedCategory.Plus.singleFunctor D 0 ⟶
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus where
  app X := DerivedCategory.Plus.Q.map ((plusSingleIso F).hom.app X) ≫
    F.rightDerivedFunctorPlusUnit.app ((plusSingleComplex C).obj X)
  naturality X Y f := by
    have h₁ := congrArg DerivedCategory.Plus.Q.map ((plusSingleIso F).hom.naturality f)
    have h₂ := F.rightDerivedFunctorPlusUnit.naturality ((plusSingleComplex C).map f)
    rw [Functor.map_comp, Functor.map_comp] at h₁
    change DerivedCategory.Plus.Q.map ((plusSingleComplex D).map (F.map f)) ≫ _ ≫ _ =
      (_ ≫ _) ≫ F.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map ((plusSingleComplex C).map f))
    rw [Category.assoc]
    erw [← h₂]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) h₁

/-- The canonical morphism `F(X)[0] ⟶ RF(X[0]⟦0⟧)`, natural in `X`. -/
def plusSingleShiftUnit : F ⋙ DerivedCategory.Plus.singleFunctor D 0 ⟶
    DerivedCategory.Plus.singleFunctor C 0 ⋙ shiftFunctor (DerivedCategory.Plus C) (0 : ℤ) ⋙
      F.rightDerivedFunctorPlus :=
  plusSingleUnit F ≫ Functor.whiskerLeft (DerivedCategory.Plus.singleFunctor C 0)
    (Functor.whiskerRight (shiftFunctorZero (DerivedCategory.Plus C) ℤ).inv
      F.rightDerivedFunctorPlus)

/-- The canonical morphism `F(X) ⟶ H⁰(RF(X[0]))`, natural in `X`. -/
def derivedHZeroUnit : F ⟶ derivedH F 0 where
  app X := (DerivedCategory.singleFunctorCompHomologyFunctorIso D 0).inv.app (F.obj X) ≫
    (DerivedCategory.homologyFunctor D 0).map (DerivedCategory.Plus.ι.map
      ((plusSingleShiftUnit F).app X))
  naturality X Y f := by
    have h₁ := (DerivedCategory.singleFunctorCompHomologyFunctorIso D 0).inv.naturality (F.map f)
    have h₂ := congrArg (fun k => (DerivedCategory.homologyFunctor D 0).map
      (DerivedCategory.Plus.ι.map k)) ((plusSingleShiftUnit F).naturality f)
    simp only [Functor.map_comp] at h₂
    rw [Category.assoc]
    refine Eq.trans ?_ (congrArg (_ ≫ ·) h₂)
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) h₁).trans ?_
    exact Category.assoc _ _ _

/-- `H⁰(RF(X[n]))` is the `n`-th cohomology of `RF(X[0])`. -/
def derivedHIso (n : ℤ) (X : C) : (derivedH F n).obj X ≅
    (DerivedCategory.homologyFunctor D n).obj (DerivedCategory.Plus.ι.obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X))) :=
  (DerivedCategory.homologyFunctor D 0).mapIso
      (((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).commShiftIso n).app
        ((DerivedCategory.Plus.singleFunctor C 0).obj X)) ≪≫
    ((DerivedCategory.homologyFunctor D 0).isoShift n).app _ ≪≫
    (eqToIso (DerivedCategory.shift_homologyFunctor D n)).app _

/-- For a natural number `n`, the object `H⁰(RF(X[n]))` is isomorphic to the value at `X` of the
`n`-th right derived functor of `F`. -/
def derivedHIsoRightDerived (n : ℕ) (X : C) :
    (derivedH F (n : ℤ)).obj X ≅ (F.rightDerived n).obj X :=
  derivedHIso F n X ≪≫
    MathlibExt.HomologicalAlgebra.RightDerivedCohomology.derivedCohomologyIso F X n

/-- For a natural number `n`, the functor `X ↦ H⁰(RF(X[n + 1]))` vanishes on injective objects. -/
theorem isZero_derivedH_succ_of_injective (n : ℕ) (X : C) [Injective X] :
    IsZero ((derivedH F ((n + 1 : ℕ) : ℤ)).obj X) :=
  (F.isZero_rightDerived_obj_injective_succ n X).of_iso (derivedHIsoRightDerived F (n + 1) X)

open MathlibExt.HomologicalAlgebra.RightDerivedCohomology in
/-- The functor `X ↦ H⁰(RF(X[n]))` vanishes for `n < 0`. -/
theorem isZero_derivedH_of_neg {n : ℤ} (hn : n < 0) (X : C) : IsZero ((derivedH F n).obj X) := by
  refine IsZero.of_iso ?_ (derivedHIso F n X)
  let I := injectiveResolution X
  let K := resolutionHomotopyPlus I
  let L := (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex
  have hi : IsIso (F.rightDerivedFunctorPlusUnith.app K) := resolutionUnitIsIso F I
  let e : (DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X)) ≅
        (HomologicalComplex.homologyFunctor D (.up ℤ) n).obj L :=
    (DerivedCategory.Plus.homologyFunctor D n).mapIso
      (F.rightDerivedFunctorPlus.mapIso (resolutionDerivedIso I)) ≪≫
    (DerivedCategory.Plus.homologyFunctor D n).mapIso
      (asIso (F.rightDerivedFunctorPlusUnith.app K)).symm ≪≫
    (DerivedCategory.homologyFunctor D n).mapIso ((DerivedCategory.Plus.QhCompιIsoιCompQh D).app
      (F.mapHomotopyCategoryPlus.obj K)) ≪≫
    (DerivedCategory.homologyFunctorFactorsh D n).app
      (F.mapHomotopyCategoryPlus.obj K).obj ≪≫
    (HomotopyCategory.homologyFunctor D (.up ℤ) n).mapIso
      ((F.mapHomotopyCategoryFactors (.up ℤ)).app I.cochainComplex) ≪≫
    (HomotopyCategory.homologyFunctorFactors D (.up ℤ) n).app L
  refine IsZero.of_iso ?_ e
  apply ShortComplex.isZero_homology_of_isZero_X₂
  exact F.map_isZero (I.cochainComplex.isZero_of_isStrictlyGE 0 n hn)

/-- For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, the morphism `H⁰(RF(X₁[0])) ⟶ H⁰(RF(X₂[0]))`
is a monomorphism. -/
theorem mono_derivedH_zero (S : ShortComplex.ShortExactSequences C) :
    Mono ((derivedH F 0).map S.obj.f) := by
  let := derivedHZeroShift F
  refine ((derivedHZero F).homologySequence_mono_shift_map_mor₁_iff _
    (Plus.singleTriangle_distinguished S) (-1) 0 (by lia)).2 ?_
  exact (isZero_derivedH_of_neg F (by lia) S.obj.X₃).eq_of_src _ _

private theorem isIso_derivedHZeroUnit_app_of_injective (X : C) [Injective X] :
    IsIso ((derivedHZeroUnit F).app X) := by
  let X' : InjectiveObject C := ⟨X, inferInstance⟩
  let K : CochainComplex.Plus (InjectiveObject C) :=
    ⟨(CochainComplex.singleFunctor (InjectiveObject C) 0).obj X', ⟨0, inferInstance⟩⟩
  let e : (InjectiveObject.ι C).mapCochainComplexPlus.obj K ≅ (plusSingleComplex C).obj X :=
    ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex (InjectiveObject.ι C)
      (ComplexShape.up ℤ) 0).app X')
  have h₁ : IsIso (F.rightDerivedFunctorPlusUnit.app ((plusSingleComplex C).obj X)) := by
    rw [← NatTrans.isIso_app_iff_of_iso _ e]
    infer_instance
  have h₃ : IsIso ((plusSingleUnit F).app X) := by
    dsimp only [plusSingleUnit]
    infer_instance
  have h₄ : IsIso ((plusSingleShiftUnit F).app X) := by
    dsimp only [plusSingleShiftUnit]
    rw [NatTrans.comp_app]
    infer_instance
  dsimp only [derivedHZeroUnit]
  infer_instance

/-- For a left exact functor `F`, the canonical morphism `F(X) ⟶ H⁰(RF(X[0]))`, natural in `X`, is
an isomorphism. -/
theorem isIso_derivedHZeroUnit [PreservesFiniteLimits F] : IsIso (derivedHZeroUnit F) := by
  have hinj (X : C) [Injective X] := isIso_derivedHZeroUnit_app_of_injective F X
  have hmono (X : C) : Mono ((derivedHZeroUnit F).app X) := by
    have h : (derivedHZeroUnit F).app X ≫ (derivedH F 0).map (Injective.ι X) =
        F.map (Injective.ι X) ≫ (derivedHZeroUnit F).app (Injective.under X) :=
      ((derivedHZeroUnit F).naturality _).symm
    have : IsIso ((derivedHZeroUnit F).app (Injective.under X)) := hinj _
    have : Mono ((derivedHZeroUnit F).app X ≫ (derivedH F 0).map (Injective.ι X)) := by
      rw [h]; infer_instance
    exact mono_of_mono _ ((derivedH F 0).map (Injective.ι X))
  have happ (X : C) : IsIso ((derivedHZeroUnit F).app X) := by
    let S : ShortComplex C := ShortComplex.mk (Injective.ι X) (cokernel.π (Injective.ι X))
      (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
        mono_f := inferInstanceAs (Mono (Injective.ι X))
        epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι X))) }
    have hI : IsIso ((derivedHZeroUnit F).app S.X₂) := hinj (Injective.under X)
    have hTm : Mono ((derivedH F 0).map S.f) := mono_derivedH_zero F ⟨S, hS⟩
    have hFe : (S.map F).Exact := hS.exact.map_of_mono_of_preservesKernel F inferInstance
      inferInstance
    have hFm : Mono (S.map F).f := inferInstanceAs (Mono (F.map S.f))
    have hz : ((derivedH F 0).map S.f ≫ CategoryTheory.inv ((derivedHZeroUnit F).app S.X₂)) ≫
        (S.map F).g = 0 := by
      have := hmono S.X₃
      rw [← cancel_mono ((derivedHZeroUnit F).app S.X₃), zero_comp, Category.assoc, Category.assoc]
      have hn := (derivedHZeroUnit F).naturality S.g
      change _ ≫ _ ≫ F.map S.g ≫ _ = 0
      rw [hn, IsIso.inv_hom_id_assoc, ← Functor.map_comp, S.zero, Functor.map_zero]
    let l := hFe.lift _ hz
    have hl : l ≫ F.map S.f = _ := hFe.lift_f _ hz
    refine ⟨l, ?_, ?_⟩
    · rw [← cancel_mono (F.map S.f), Category.assoc, hl, Category.id_comp, ← Category.assoc]
      have hn := (derivedHZeroUnit F).naturality S.f
      change ((derivedHZeroUnit F).app S.X₁ ≫ _) ≫ _ = _
      rw [← hn, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · rw [← cancel_mono ((derivedH F 0).map S.f), Category.assoc, Category.id_comp]
      have hn := (derivedHZeroUnit F).naturality S.f
      change l ≫ (derivedHZeroUnit F).app S.X₁ ≫ _ = _
      rw [← hn, ← Category.assoc, hl, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact NatIso.isIso_of_isIso_app _

/-- The functors `X ↦ H⁰(RF(X[n]))`, for natural numbers `n`, as a cohomological δ-functor. -/
def derivedDeltaFunctor : CohomologicalDeltaFunctor C D where
  T n := derivedH F n
  additive _ := inferInstance
  connecting n :=
    { app S := derivedHδ F n S
      naturality {S S'} f := by
        let := derivedHZeroShift F
        exact (derivedHZero F).homologySequenceδ_naturality (Plus.singleTriangleMap f) n (n + 1)
          rfl }
  exactLeft n S := by
    let := derivedHZeroShift F
    exact ⟨(derivedHZero F).homologySequenceδ_comp _ (Plus.singleTriangle_distinguished S) _ _ rfl,
      (derivedHZero F).homologySequence_exact₁ _ (Plus.singleTriangle_distinguished S) _ _ rfl⟩
  exactMiddle n S := by
    let := derivedHZeroShift F
    exact ⟨(derivedHZero F).homologySequence_comp _ (Plus.singleTriangle_distinguished S) _,
      (derivedHZero F).homologySequence_exact₂ _ (Plus.singleTriangle_distinguished S) _⟩
  exactRight n S := by
    let := derivedHZeroShift F
    exact ⟨(derivedHZero F).comp_homologySequenceδ _ (Plus.singleTriangle_distinguished S) _ _ rfl,
      (derivedHZero F).homologySequence_exact₃ _ (Plus.singleTriangle_distinguished S) _ _ rfl⟩
  monoZero := mono_derivedH_zero F

/-- The terms of positive degree of the δ-functor `derivedDeltaFunctor F` are effaceable. -/
theorem derivedDeltaFunctor_isEffaceable (n : ℕ) :
    ((derivedDeltaFunctor F).T (n + 1)).IsEffaceable :=
  isEffaceable_of_isZero_obj_injective _ fun I _ => isZero_derivedH_succ_of_injective F n I

/-- For a left exact functor `F`, the term of degree zero of `derivedDeltaFunctor F` is `F`. -/
def derivedDeltaFunctorZeroIso [PreservesFiniteLimits F] : (derivedDeltaFunctor F).T 0 ≅ F :=
  letI := isIso_derivedHZeroUnit F
  (asIso (derivedHZeroUnit F)).symm

end CategoryTheory.Functor
