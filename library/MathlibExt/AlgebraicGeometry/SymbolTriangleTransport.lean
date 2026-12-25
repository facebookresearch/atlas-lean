/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DeligneSymbolModels
public import MathlibExt.Algebra.Homology.CochainComplex.SymbolFilteredSplittings
public import MathlibExt.Algebra.Homology.HomologicalComplex.ConeBoundary
public import MathlibExt.Algebra.Homology.Functor

/-!
# The middle cohomology map of a Koszul filtration step

Recover cohomology maps through the fully faithful tilde functor. The cone boundary
identifies the connecting map in the derived triangle with the one used to lift maps
of short exact sequences.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open HomologicalComplex CochainComplex DerivedCategory
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.DeligneSymbolModels

open AffineDerivedCoefficientModules

set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

section Boundary

variable {C D : Type*} [Category* C] [Abelian C] [Category* D]
  {i : ℤ} {F : C ⥤ D} {L : DerivedCategory C ⥤ D}
  (η : Q ⋙ L ≅ HomologicalComplex.homologyFunctor C (.up ℤ) i ⋙ F)

private def shiftedFactor (A : CochainComplex C ℤ) :
    L.obj ((Q.obj A)⟦(1 : ℤ)⟧) ≅ F.obj (A.homology (i + 1)) :=
  L.mapIso ((Q.commShiftIso (1 : ℤ)).app A).symm ≪≫ η.app _ ≪≫
    F.mapIso ((CochainComplex.ShiftSequence.shiftIso C 1 i (i + 1) (by omega)).app A)

@[reassoc]
private theorem factor_map {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    L.map (Q.map f) ≫ η.hom.app B = η.hom.app A ≫ F.map (homologyMap f i) :=
  η.hom.naturality f

@[reassoc]
private theorem shiftedFactor_map {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    L.map ((Q.map f)⟦(1 : ℤ)⟧') ≫ (shiftedFactor η B).hom =
      (shiftedFactor η A).hom ≫ F.map (homologyMap f (i + 1)) := by
  have e := (CochainComplex.ShiftSequence.shiftIso C 1 i (i + 1) (by omega)).hom.naturality f
  dsimp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at e
  dsimp only [shiftedFactor, Functor.mapIso_hom, Iso.symm_hom, Iso.trans_hom, Iso.app_hom,
    Iso.app_inv]
  rw [← L.map_comp_assoc, Functor.commShiftIso_inv_naturality, L.map_comp, assoc,
    factor_map_assoc, ← F.map_comp, e, F.map_comp, assoc, assoc]

@[reassoc]
private theorem factor_delta {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) :
    L.map (triangleOfSESδ hS) ≫ (shiftedFactor η S.X₁).hom =
      η.hom.app S.X₃ ≫ F.map (hS.δ i (i + 1) rfl) := by
  have := mappingCone.quasiIso_descShortComplex hS
  rw [← cancel_epi (L.map (Q.map (mappingCone.descShortComplex S))),
    ← L.map_comp_assoc, descShortComplex_triangleOfSESδ, L.map_comp, assoc, factor_map_assoc]
  dsimp only [shiftedFactor, Functor.mapIso_hom, Iso.symm_hom, Iso.trans_hom, Iso.app_hom,
    Iso.app_inv]
  rw [← L.map_comp_assoc ((Q.commShiftIso (1 : ℤ)).hom.app _),
    Iso.hom_inv_id_app, L.map_id, id_comp,
    factor_map_assoc, ← F.map_comp, mappingCone.homologyMap_triangle_mor₃_comp_shiftIso hS,
    F.map_comp]

end Boundary

section Transport

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  {F : C ⥤ D} [F.Faithful]
  {E : DerivedCategory C ⥤ DerivedCategory D} [E.CommShift ℤ]
  (η : ∀ i : ℤ, Q ⋙ E ⋙ DerivedCategory.homologyFunctor D i ≅
    HomologicalComplex.homologyFunctor C (.up ℤ) i ⋙ F)
  {A B : CochainComplex C ℤ}

private theorem shift_agree {X Y : DerivedCategory D} (f g : X ⟶ Y)
    (h : ∀ i, (DerivedCategory.homologyFunctor D i).map f =
      (DerivedCategory.homologyFunctor D i).map g) (i : ℤ) :
    (DerivedCategory.homologyFunctor D i).map (f⟦(1 : ℤ)⟧') =
      (DerivedCategory.homologyFunctor D i).map (g⟦(1 : ℤ)⟧') := by
  let H := DerivedCategory.homologyFunctor D 0
  let e := H.shiftIso (1 : ℤ) i (i + 1) (by omega)
  have eq (k : X ⟶ Y) : (DerivedCategory.homologyFunctor D i).map (k⟦(1 : ℤ)⟧') ≫
      e.hom.app Y = e.hom.app X ≫ (DerivedCategory.homologyFunctor D (i + 1)).map k :=
    e.hom.naturality k
  rw [← cancel_mono (e.hom.app Y), eq, eq, h]

include η in
private theorem boundary_square {S T : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) (hT : T.ShortExact)
    (a : S.X₁ ⟶ T.X₁) (c : S.X₃ ⟶ T.X₃)
    (w : E.mapTriangle.obj (triangleOfSES hS) ⟶ E.mapTriangle.obj (triangleOfSES hT))
    (ha : ∀ i, (DerivedCategory.homologyFunctor D i).map w.hom₁ =
      (DerivedCategory.homologyFunctor D i).map (E.map (Q.map a)))
    (hc : ∀ i, (DerivedCategory.homologyFunctor D i).map w.hom₃ =
      (DerivedCategory.homologyFunctor D i).map (E.map (Q.map c))) (i : ℤ) :
    hS.δ i (i + 1) rfl ≫ homologyMap a (i + 1) =
      homologyMap c i ≫ hT.δ i (i + 1) rfl := by
  let H := DerivedCategory.homologyFunctor D i
  have eq : H.map ((E.map (triangleOfSESδ hS) ≫ (E.commShiftIso (1 : ℤ)).hom.app _) ≫
      w.hom₁⟦(1 : ℤ)⟧') = H.map (w.hom₃ ≫ E.map (triangleOfSESδ hT) ≫
        (E.commShiftIso (1 : ℤ)).hom.app _) := congrArg H.map w.comm₃
  rw [H.map_comp, H.map_comp, H.map_comp, H.map_comp, shift_agree _ _ ha, hc, assoc,
    ← H.map_comp ((E.commShiftIso (1 : ℤ)).hom.app _),
    ← E.commShiftIso_hom_naturality, H.map_comp, ← assoc, ← assoc,
    cancel_mono] at eq
  let L := E ⋙ H
  change L.map (triangleOfSESδ hS) ≫ L.map ((Q.map a)⟦(1 : ℤ)⟧') =
    L.map (Q.map c) ≫ L.map (triangleOfSESδ hT) at eq
  apply F.map_injective
  rw [F.map_comp, F.map_comp, ← cancel_epi ((η i).hom.app S.X₃),
    ← factor_delta_assoc (η i) hS, ← shiftedFactor_map, ← assoc, eq,
    assoc, factor_delta, factor_map_assoc]

variable [F.Full]

private def recoverMap (w : E.obj (Q.obj A) ⟶ E.obj (Q.obj B)) (i : ℤ) :
    A.homology i ⟶ B.homology i :=
  F.preimage ((η i).inv.app A ≫ (DerivedCategory.homologyFunctor D i).map w ≫
    (η i).hom.app B)

omit [F.Faithful] [E.CommShift ℤ] in
@[reassoc]
private theorem recoverMap_spec (w : E.obj (Q.obj A) ⟶ E.obj (Q.obj B)) (i : ℤ) :
    (DerivedCategory.homologyFunctor D i).map w ≫ (η i).hom.app B =
      (η i).hom.app A ≫ F.map (recoverMap η w i) := by
  rw [recoverMap, F.map_preimage, Iso.hom_inv_id_app_assoc]

omit [E.CommShift ℤ] in
private theorem recoverMap_eq (w : E.obj (Q.obj A) ⟶ E.obj (Q.obj B))
    (f : A ⟶ B) (i : ℤ) :
    homologyMap f i = recoverMap η w i ↔
      (DerivedCategory.homologyFunctor D i).map (E.map (Q.map f)) =
      (DerivedCategory.homologyFunctor D i).map w := by
  rw [← cancel_mono ((η i).hom.app B), recoverMap_spec η w]
  change _ ↔ (E ⋙ DerivedCategory.homologyFunctor D i).map (Q.map f) ≫ _ = _
  rw [factor_map, cancel_epi, F.map_injective.eq_iff]

omit [E.CommShift ℤ] in
private theorem recoverMap_comp {Z : CochainComplex C ℤ}
    (u : E.obj (Q.obj A) ⟶ E.obj (Q.obj B)) (v : E.obj (Q.obj B) ⟶ E.obj (Q.obj Z)) (i : ℤ) :
    recoverMap η (u ≫ v) i = recoverMap η u i ≫ recoverMap η v i := by
  apply F.map_injective
  rw [F.map_comp, ← cancel_epi ((η i).hom.app A), ← recoverMap_spec, ← recoverMap_spec_assoc,
    ← recoverMap_spec, Functor.map_comp, assoc]

end Transport

section Field

variable {K : Type} [Field K] {D : Type*} [Category* D] [Abelian D]
  {F : ModuleCat.{0} K ⥤ D} [F.Faithful] [F.Full]
  {E : DerivedCategory (ModuleCat.{0} K) ⥤ DerivedCategory D} [E.CommShift ℤ]
  (η : ∀ i : ℤ, Q ⋙ E ⋙ DerivedCategory.homologyFunctor D i ≅
    HomologicalComplex.homologyFunctor (ModuleCat.{0} K) (.up ℤ) i ⋙ F)
  {S T : ShortComplex (CochainComplex (ModuleCat.{0} K) ℤ)}

include η in
private theorem realize_triangle (hS : S.ShortExact) (hT : T.ShortExact)
    (e : S.X₁ ≅ T.X₁) (g : S.X₃ ≅ T.X₃)
    (w : E.mapTriangle.obj (triangleOfSES hS) ⟶ E.mapTriangle.obj (triangleOfSES hT))
    (ha : ∀ i, (DerivedCategory.homologyFunctor D i).map w.hom₁ =
      (DerivedCategory.homologyFunctor D i).map (E.map (Q.map e.hom)))
    (hc : ∀ i, (DerivedCategory.homologyFunctor D i).map w.hom₃ =
      (DerivedCategory.homologyFunctor D i).map (E.map (Q.map g.hom))) :
    ∃ b : S.X₂ ≅ T.X₂, S.f ≫ b.hom = e.hom ≫ T.f ∧ b.hom ≫ T.g = S.g ≫ g.hom ∧
      ∀ i, (DerivedCategory.homologyFunctor D i).map w.hom₂ =
        (DerivedCategory.homologyFunctor D i).map (E.map (Q.map b.hom)) := by
  have strict {A B : CochainComplex (ModuleCat.{0} K) ℤ} (f : A ⟶ B) (i : ℤ) :
      homologyMap f i = recoverMap η (E.map (Q.map f)) i :=
    (recoverMap_eq η _ f i).mpr rfl
  have hf (i : ℤ) : homologyMap S.f i ≫ recoverMap η w.hom₂ i =
      homologyMap e.hom i ≫ homologyMap T.f i := by
    have he := (recoverMap_eq η w.hom₁ e.hom i).mpr (ha i).symm
    rw [he, strict S.f, strict T.f, ← recoverMap_comp, ← recoverMap_comp]
    exact congrArg (fun k ↦ recoverMap η k i) w.comm₁
  have hg (i : ℤ) : recoverMap η w.hom₂ i ≫ homologyMap T.g i =
      homologyMap S.g i ≫ homologyMap g.hom i := by
    have he := (recoverMap_eq η w.hom₃ g.hom i).mpr (hc i).symm
    rw [he, strict S.g, strict T.g, ← recoverMap_comp, ← recoverMap_comp]
    exact congrArg (fun k ↦ recoverMap η k i) w.comm₂.symm
  obtain ⟨b, h₁, h₂, hb⟩ := lift_homology_sequence hS hT e g (recoverMap η w.hom₂)
    hf hg (boundary_square η hS hT e.hom g.hom w ha hc)
  exact ⟨b, h₁, h₂, fun i ↦ ((recoverMap_eq η w.hom₂ b.hom i).mp (hb i)).symm⟩

end Field

section Tilde

variable (R : CommRingCat.{0}) [PreservesFiniteLimits (tilde.functor R)]

private def tildeHomology (i : ℤ) :
    Q ⋙ derivedTilde R ⋙ DerivedCategory.homologyFunctor (Spec R).Modules i ≅
      HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (.up ℤ) i ⋙ tilde.functor R :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (derivedTildeFactors R) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ((tilde.functor R).mapHomologicalComplex (.up ℤ))
      (DerivedCategory.homologyFunctorFactors (Spec R).Modules i) ≪≫
      HomologicalComplex.mapHomologyFunctorIso i (tilde.functor R)

end Tilde

namespace FilteredKoszulSource
-- The geometric model fixes all three typeclasses at universe zero.
set_option linter.concreteInstances false

open FourierMukai RelativeDeterminantPairings CanonicalKoszulDeterminants

variable [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]
  {Z Y : Scheme.{0}} {f : Z ⟶ Y} {m : ℕ} {N : Fin m → Z.Modules}
  {s : ∀ i : Fin m, Γ(N i, ⊤)} {A B : FullSectionKoszul N s}
  {K : Type} [Field K] [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
  {a : Spec (.of K) ⟶ Y} {P : Presentations f N (.of K) a}
  {M M' : TotalTermModel K (fun t ↦ (P t).complex)}
  (S : FilteredKoszulSource f N s A (.of K) a P M)
  (T : FilteredKoszulSource f N s B (.of K) a P M') (p : ℤ)

/-- The triangle on the sheaf side of the filtration in degree `p` over a field,
using the pushforward and pullback shift comparisons supplied by this filtration. -/
def sheafTriangle : Pretriangulated.Triangle (FourierMukai.D (Spec (.of K))) :=
  letI := S.shifts
  (derivedPushforward f ⋙ derivedPullback a).mapTriangle.obj
    (triangleOfSES (S.sheafExact p))

private theorem inv_first : (S.triangle p).inv.hom₁ = (S.comparison (p + 1)).inv := by
  apply (cancel_epi (S.comparison (p + 1)).hom).mp
  rw [Iso.hom_inv_id, ← S.triangle_first]
  exact congrArg (fun x ↦ x.hom₁) (S.triangle p).hom_inv_id

private theorem inv_middle : (S.triangle p).inv.hom₂ = (S.comparison p).inv := by
  apply (cancel_epi (S.comparison p).hom).mp
  rw [Iso.hom_inv_id, ← S.triangle_middle]
  exact congrArg (fun x ↦ x.hom₂) (S.triangle p).hom_inv_id

private theorem inv_last : (S.triangle p).inv.hom₃ = (S.gradedComparison p).inv := by
  apply (cancel_epi (S.gradedComparison p).hom).mp
  rw [Iso.hom_inv_id, ← S.triangle_last]
  exact congrArg (fun x ↦ x.hom₃) (S.triangle p).hom_inv_id

/-- For two filtered presentations of the same tuple over a field with the same
subset presentations, fix a morphism of the pushed sheaf triangles at index `p`.
Suppose strict isomorphisms at `p + 1` and on the graded quotient realize its first
and last comparisons on cohomology in every degree. A strict isomorphism at `p`
then respects both filtration arrows and realizes the prescribed middle comparison
on cohomology in every degree. -/
theorem lift_step (w : S.sheafTriangle p ⟶ T.sheafTriangle p)
    (e : (S.coefficient (p + 1)).complex.cochain ≅ (T.coefficient (p + 1)).complex.cochain)
    (g : (S.gradedCoefficient p).complex.cochain ≅ (T.gradedCoefficient p).complex.cochain)
    (ha : ∀ i, (DerivedCategory.homologyFunctor _ i).map
      ((S.comparison (p + 1)).hom ≫ w.hom₁ ≫ (T.comparison (p + 1)).inv) =
        (DerivedCategory.homologyFunctor _ i).map ((derivedTilde (.of K)).map (Q.map e.hom)))
    (hc : ∀ i, (DerivedCategory.homologyFunctor _ i).map
      ((S.gradedComparison p).hom ≫ w.hom₃ ≫ (T.gradedComparison p).inv) =
        (DerivedCategory.homologyFunctor _ i).map ((derivedTilde (.of K)).map (Q.map g.hom))) :
    ∃ b : (S.coefficient p).complex.cochain ≅ (T.coefficient p).complex.cochain,
      S.inclusion p ≫ b.hom = e.hom ≫ T.inclusion p ∧
      b.hom ≫ T.quotient p = S.quotient p ≫ g.hom ∧
      ∀ i, (DerivedCategory.homologyFunctor _ i).map
        ((S.comparison p).hom ≫ w.hom₂ ≫ (T.comparison p).inv) =
          (DerivedCategory.homologyFunctor _ i).map ((derivedTilde (.of K)).map (Q.map b.hom)) := by
  let v := (S.triangle p).hom ≫ w ≫ (T.triangle p).inv
  have h₁ : v.hom₁ = (S.comparison (p + 1)).hom ≫ w.hom₁ ≫ (T.comparison (p + 1)).inv := by
    rw [← S.triangle_first, ← T.inv_first]
    rfl
  have h₂ : v.hom₂ = (S.comparison p).hom ≫ w.hom₂ ≫ (T.comparison p).inv := by
    rw [← S.triangle_middle, ← T.inv_middle]
    rfl
  have h₃ : v.hom₃ = (S.gradedComparison p).hom ≫ w.hom₃ ≫ (T.gradedComparison p).inv := by
    rw [← S.triangle_last, ← T.inv_last]
    rfl
  let ff := tilde.fullyFaithfulFunctor (R := CommRingCat.of K)
  have := ff.faithful
  have := ff.full
  let inst := derivedTildeShift (.of K)
  obtain ⟨b, hf, hg, hb⟩ := realize_triangle (K := K) (tildeHomology (.of K))
    (S.coefficientExact p) (T.coefficientExact p) e g v
    (by intro i; rw [h₁]; exact ha i) (by intro i; rw [h₃]; exact hc i)
  exact ⟨b, hf, hg, fun i ↦ by rw [← h₂]; exact hb i⟩

end FilteredKoszulSource

end MathlibExt.AlgebraicGeometry.DeligneSymbolModels
