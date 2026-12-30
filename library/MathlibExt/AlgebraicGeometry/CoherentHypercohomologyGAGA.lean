/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import MathlibExt.AlgebraicGeometry.AffineModuleExactness
public import MathlibExt.AlgebraicGeometry.AffineModuleVanishing
public import MathlibExt.AlgebraicGeometry.AnalyticAffineCohomology
public import MathlibExt.AlgebraicGeometry.AnalyticResidueModule
public import MathlibExt.AlgebraicGeometry.AnalyticSkyscraper
public import MathlibExt.AlgebraicGeometry.FinitePresentationSections
public import MathlibExt.AlgebraicGeometry.OpenExtension
public import MathlibExt.AlgebraicGeometry.CoherentAnalyticHypercohomology
public import MathlibExt.CategoryTheory.Triangulated.CountableComparison

import MathlibExt.Algebra.Homology.DerivedCategory.AdaptedClass
import MathlibExt.CategoryTheory.CountableExt

/-!
# GAGA for bounded coherent hypercohomology

Let `X` be a scheme over the complex numbers that is smooth of relative dimension `d` and proper,
with a complex manifold structure on its complex points for which regular functions are holomorphic,
and assume that the analytic pullback of modules preserves finite limits.

## Main results

* `comparable_single`: for one finitely presented module in degree zero, the comparison map from
  algebraic to analytic cohomology is bijective in every degree.
* `WantedExt.AlgebraicGeometry.CoherentHypercohomologyGAGAWanted.comparison_bijective`: the
  comparison map on hypercohomology is bijective in every degree for bounded complexes of modules
  with finitely presented terms.

References: J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6
(1956), 1–42, Théorème 1 (projective case), https://doi.org/10.5802/aif.59 (not read; unverified);
A. Grothendieck, SGA 1, Exposé XII, Théorème 4.2 (proper case) (not read; unverified).
-/

/- Route of the proof.

1. A bounded complex is reached from its terms by distinguished triangles
   (`Q_obj_mem_of_bounded`), so one finitely presented module in degree zero suffices.
2. Such a module is reached from its extensions from finitely many affine opens by an iterated cone
   (`comparable_of_affineModule`), so the modules `affineModule X W` of finitely generated modules
   over the ring `A` of functions on an affine open `W` suffice.
3. These are treated by Noetherian induction over `A` (`homBijective_of_countableHomRank`). The
   residue fields of closed points are computed directly (`comparable_residue`). At a prime `p` that
   is not maximal there is a function `f` with `f - c` outside `p` for every constant `c`. The
   induction hypothesis makes every `f - c` act bijectively on the obstruction groups of `A ⧸ p`,
   and a nonzero vector space with such an operator has uncountable dimension.
4. The analytic groups have countable dimension (`countableHomRank_affineModule`). For the module
   `A` itself this follows from the finite dimension of the cohomology of analytic line bundles
   (`AnalyticBoundedFamilies.Cocycle.exists_finite_span`), since every class comes from a class with
   poles of bounded order along the complement of `W` (`exists_countable_span_extFun`). For finitely
   generated modules it follows by descending induction on the degree (`rank_ext_le_aleph0`).
-/

public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MathlibExt.Algebra.Category.ModuleCat
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.CoherentAnalyticHypercohomology
open MathlibExt.CategoryTheory.Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace MathlibExt.AlgebraicGeometry.CoherentHypercohomologyGAGA

variable (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d] [RegularFunctions X d]
  [PreservesFiniteLimits (pullback X d)]

/-- The complexes of modules on which the comparison map is bijective in every degree. -/
abbrev comparable : ObjectProperty (DerivedCategory X.left.Modules) :=
  homBijective (derivedPullback X d) (algebraicUnit X)

/-- The comparison map of a complex is bijective in every degree when the complex is comparable. -/
theorem comparison_bijective_of_comparable (K : CochainComplex X.left.Modules ℤ)
    (h : comparable X d (DerivedCategory.Q.obj K)) (n : ℤ) :
    Function.Bijective (comparison X d K n) := by
  have h₁ := (homBijective_iff _ _ _).1 h n
  let e : ((derivedPullback X d).obj (algebraicUnit X) ⟶
      (derivedPullback X d).obj ((DerivedCategory.Q.obj K)⟦n⟧)) ≃
      AnalyticHypercohomology X d K n :=
    (derivedUnitIso X d).homCongr
      (((derivedPullback X d).commShiftIso n).app (DerivedCategory.Q.obj K))
  exact e.bijective.comp h₁

/-- The quasi-coherent module on `X` obtained by extending a module over the ring of functions of an
affine open `W` along the inclusion of `W`. -/
def affineModule (W : X.left.affineOpens) :
    ModuleCat.{0} Γ(X.left, W) ⥤ X.left.Modules :=
  tilde.functor _ ⋙ Scheme.Modules.pushforward W.2.fromSpec

instance affineModule_additive (W : X.left.affineOpens) : (affineModule X W).Additive := by
  unfold affineModule
  infer_instance

/-- The structure of a complex algebra on the functions of an open subset of `X`. -/
@[reducible]
def functionsAlgebra (U : X.left.Opens) : Algebra ℂ Γ(X.left, U) :=
  (ComplexAnalytification.ComplexPoints.constHom (y := X.hom) U).toAlgebra

/-- Functions on an affine open: a prime that is not maximal has a function that differs from every
constant modulo the prime. -/
theorem exists_sub_constant_notMem (W : X.left.affineOpens)
    (p : Ideal Γ(X.left, W)) (hp : p.IsPrime) (hm : ¬ p.IsMaximal) :
    letI := functionsAlgebra X (W : X.left.Opens)
    ∃ f : Γ(X.left, W), ∀ c : ℂ, f - algebraMap ℂ _ c ∉ p := by
  let _ := functionsAlgebra X (W : X.left.Opens)
  by_contra! h
  -- Otherwise the quotient by `p` is a nonzero quotient of `ℂ`, hence a field.
  refine hm (Ideal.Quotient.maximal_of_isField p ?_)
  have hs : Function.Surjective
      ((Ideal.Quotient.mk p).comp (algebraMap ℂ Γ(X.left, W))) := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc⟩ := h f
    exact ⟨c, ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 hc).symm⟩
  have : Nontrivial (Γ(X.left, W) ⧸ p) := Ideal.Quotient.nontrivial_iff.2 hp.ne_top
  let e : ℂ ≃+* (Γ(X.left, W) ⧸ p) := RingEquiv.ofBijective _ ⟨RingHom.injective _, hs⟩
  exact e.symm.toMulEquiv.isField (Field.toIsField ℂ)

/-- A proper scheme over the complex numbers is separated. -/
theorem isSeparated_of_isProper [IsProper X.hom] : X.left.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← terminal.comp_from X.hom]
  infer_instance

/-- Extension from an affine open is exact. -/
theorem affineModule_shortExact [IsProper X.hom] (W : X.left.affineOpens)
    (S : ShortComplex (ModuleCat.{0} Γ(X.left, W))) (hS : S.ShortExact) :
    (S.map (affineModule X W)).ShortExact :=
  have := isSeparated_of_isProper X
  AffineModuleExactness.shortExact_map_tilde_pushforward W.2 S hS

/-- Modules extended from an affine open have no cohomology in nonzero degrees. -/
theorem subsingleton_hom_affineModule [IsProper X.hom] (W : X.left.affineOpens)
    (M : ModuleCat.{0} Γ(X.left, W)) (n : ℤ) (hn : n ≠ 0) :
    Subsingleton (algebraicUnit X ⟶
      ((DerivedCategory.singleFunctor X.left.Modules 0).obj ((affineModule X W).obj M))⟦n⟧) := by
  rcases lt_or_gt_of_ne hn with hn | hn
  · let t := DerivedCategory.TStructure.t (C := X.left.Modules)
    have h₂ : t.IsGE (((DerivedCategory.singleFunctor X.left.Modules 0).obj
        ((affineModule X W).obj M))⟦n⟧) (-n) := t.isGE_shift _ 0 n (-n) (by lia)
    have h₁ : t.IsLE (algebraicUnit X) 0 :=
      inferInstanceAs (DerivedCategory.IsLE ((DerivedCategory.singleFunctor X.left.Modules 0).obj
        (AffineModuleVanishing.unitModule X.left)) 0)
    exact subsingleton_of_forall_eq 0 fun f ↦
      t.zero_of_isLE_of_isGE f 0 (-n) (by lia) h₁ h₂
  · have := isSeparated_of_isProper X
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    have : IsNoetherianRing Γ(X.left, W) := IsLocallyNoetherian.component_noetherian W
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by lia⟩
    have h : Subsingleton (Abelian.Ext (AffineModuleVanishing.unitModule X.left)
        ((affineModule X W).obj M) (m + 1)) :=
      AffineModuleVanishing.subsingleton_ext_unit_tilde_pushforward W.2 m M
    exact @Equiv.subsingleton _ _ (Abelian.Ext.homEquiv
      (X := AffineModuleVanishing.unitModule X.left) (Y := (affineModule X W).obj M)
      (n := m + 1)).symm h

/-- The analytic pullback of a module has no cohomology in negative degrees. -/
theorem subsingleton_hom_of_neg (F : X.left.Modules) (n : ℤ) (hn : n < 0) :
    Subsingleton ((derivedPullback X d).obj (algebraicUnit X) ⟶
      (derivedPullback X d).obj
        (((DerivedCategory.singleFunctor X.left.Modules 0).obj F)⟦n⟧)) := by
  let t := DerivedCategory.TStructure.t (C := AnalyticModules X d)
  let e₁ : (derivedPullback X d).obj (algebraicUnit X) ≅
      (DerivedCategory.singleFunctor (AnalyticModules X d) 0).obj
        ((pullback X d).obj (SheafOfModules.unit X.left.ringCatSheaf)) :=
    ((pullback X d).mapDerivedCategorySingleFunctor 0).app _
  let e₂ : (derivedPullback X d).obj
      (((DerivedCategory.singleFunctor X.left.Modules 0).obj F)⟦n⟧) ≅
      ((DerivedCategory.singleFunctor (AnalyticModules X d) 0).obj
        ((pullback X d).obj F))⟦n⟧ :=
    ((derivedPullback X d).commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (((pullback X d).mapDerivedCategorySingleFunctor 0).app F)
  have h₂ : t.IsGE (((DerivedCategory.singleFunctor (AnalyticModules X d) 0).obj
      ((pullback X d).obj F))⟦n⟧) (-n) := t.isGE_shift _ 0 n (-n) (by lia)
  constructor
  intro f g
  rw [← cancel_epi e₁.inv, ← cancel_mono e₂.hom, ← sub_eq_zero]
  exact t.zero_of_isLE_of_isGE _ 0 (-n) (by lia) inferInstance h₂

/-- The comparison map is injective in degree zero. -/
theorem injective_map_zero [IsProper X.hom]
    (W : X.left.affineOpens) (M : ModuleCat.{0} Γ(X.left, W)) :
    Function.Injective (fun f : algebraicUnit X ⟶
      ((DerivedCategory.singleFunctor X.left.Modules 0).obj
        ((affineModule X W).obj M))⟦(0 : ℤ)⟧ ↦ (derivedPullback X d).map f) := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have h₀ (f : algebraicUnit X ⟶ ((DerivedCategory.singleFunctor X.left.Modules 0).obj
      ((affineModule X W).obj M))⟦(0 : ℤ)⟧) (hf : (derivedPullback X d).map f = 0) : f = 0 := by
    -- Such a morphism comes from a morphism of modules.
    let e := (shiftFunctorZero (DerivedCategory X.left.Modules) ℤ).app
      ((DerivedCategory.singleFunctor X.left.Modules 0).obj ((affineModule X W).obj M))
    obtain ⟨s, hs⟩ := (DerivedCategory.singleFunctor X.left.Modules 0).map_surjective
      (X := AffineModuleVanishing.unitModule X.left) (f ≫ e.hom)
    have h₁ : (derivedPullback X d).map
        ((DerivedCategory.singleFunctor X.left.Modules 0).map s) = 0 := by
      rw [hs, Functor.map_comp, hf, zero_comp]
    have h₂ : (DerivedCategory.singleFunctor (AnalyticModules X d) 0).map
        ((pullback X d).map s) = 0 := by
      have h := ((pullback X d).mapDerivedCategorySingleFunctor 0).hom.naturality s
      rw [Functor.comp_map, h₁, zero_comp] at h
      exact (cancel_epi _).1 (h.symm.trans comp_zero.symm)
    have h₃ : (pullback X d).map s = 0 :=
      (DerivedCategory.singleFunctor (AnalyticModules X d) 0).map_injective
        (h₂.trans (Functor.map_zero _ _ _).symm)
    have h₄ := AnalyticSkyscraper.eq_zero_of_pullback_map_unit_eq_zero X d s h₃
    rw [h₄, Functor.map_zero] at hs
    exact (cancel_mono e.hom).1 (hs.symm.trans zero_comp.symm)
  intro f g hfg
  refine sub_eq_zero.1 (h₀ (f - g) ?_)
  rw [Functor.map_sub, sub_eq_zero]
  exact hfg

/-- The derived analytic pullback of a shift of a module in degree zero is the shift of the analytic
pullback of the module. -/
private def shiftSingleIso (F : X.left.Modules) (q : ℕ) :
    (derivedPullback X d).obj
      (((DerivedCategory.singleFunctor X.left.Modules 0).obj F)⟦(q : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (AnalyticModules X d) 0).obj
        ((pullback X d).obj F))⟦(q : ℤ)⟧ :=
  ((derivedPullback X d).commShiftIso (q : ℤ)).app _ ≪≫
    (shiftFunctor _ (q : ℤ)).mapIso (((pullback X d).mapDerivedCategorySingleFunctor 0).app F)

private theorem shiftSingleIso_naturality {F F' : X.left.Modules} (φ : F ⟶ F') (q : ℕ) :
    (derivedPullback X d).map
        (((DerivedCategory.singleFunctor X.left.Modules 0).map φ)⟦(q : ℤ)⟧') ≫
      (shiftSingleIso X d F' q).hom = (shiftSingleIso X d F q).hom ≫
        ((DerivedCategory.singleFunctor (AnalyticModules X d) 0).map
          ((pullback X d).map φ))⟦(q : ℤ)⟧' := by
  let s := shiftFunctor (DerivedCategory (AnalyticModules X d)) (q : ℤ)
  let a := ((derivedPullback X d).commShiftIso (q : ℤ)).hom
  let b := ((pullback X d).mapDerivedCategorySingleFunctor 0).hom
  let φ' := (DerivedCategory.singleFunctor X.left.Modules 0).map φ
  have h₁ : (derivedPullback X d).map (φ'⟦(q : ℤ)⟧') ≫ a.app _ =
      a.app _ ≫ s.map ((derivedPullback X d).map φ') := a.naturality φ'
  have h₂ : s.map ((derivedPullback X d).map φ') ≫ s.map (b.app F') =
      s.map (b.app F) ≫ s.map ((DerivedCategory.singleFunctor (AnalyticModules X d) 0).map
        ((pullback X d).map φ)) := by
    rw [← s.map_comp, ← s.map_comp]
    exact congrArg s.map (b.naturality φ)
  change (derivedPullback X d).map (φ'⟦(q : ℤ)⟧') ≫ a.app _ ≫ s.map (b.app F') =
    (a.app _ ≫ s.map (b.app F)) ≫ s.map _
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- The analytic cohomology of a finitely generated module extended from an affine open has at most
countable dimension. -/
theorem countableHomRank_affineModule [IsProper X.hom] (W : X.left.affineOpens)
    (M : ModuleCat.{0} Γ(X.left, W)) [Module.Finite Γ(X.left, W) M] (n : ℤ) :
    letI := functionsAlgebra X (W : X.left.Opens)
    CountableHomRank ((affineModule X W ⋙ DerivedCategory.singleFunctor X.left.Modules 0) ⋙
      shiftFunctor _ n ⋙ derivedPullback X d)
      ((derivedPullback X d).obj (algebraicUnit X)) M := by
  let _ := functionsAlgebra X (W : X.left.Opens)
  rcases lt_or_ge n 0 with hn | hn
  · have h := subsingleton_hom_of_neg X d ((affineModule X W).obj M) n hn
    refine countableHomRank_of_injective _ (V := ℂ) ?_ 0 (fun f g _ ↦ h.elim f g)
      fun r v ↦ (mul_zero r).symm
    rw [CommSemiring.rank_self]
    exact Cardinal.one_le_aleph0
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have hext : HasExt.{0} (AnalyticModules X d) := hasExt_of_enoughInjectives.{0} _
  let _ := AnalyticLinearity.linear X d
  let N : AnalyticModules X d := (pullback X d).obj ((affineModule X W).obj M)
  have hrank : Module.rank ℂ (Abelian.Ext.{0} (FlasqueModules.freeOpen (holomorphicRingSheaf X d) ⊤)
      N q) ≤ Cardinal.aleph0 := AnalyticAffineCohomology.rank_coh_le_aleph0 (d := d) W.2 M q
  -- The morphisms in the derived category as extension classes.
  obtain ⟨α, β, hαβ⟩ := FlasqueModules.exists_unit_retract (R := holomorphicRingSheaf X d)
  obtain ⟨φ, hφ, hφ'⟩ := MathlibExt.CategoryTheory.CountableExt.exists_embedding_ext (q := q)
    (derivedUnitIso X d) (shiftSingleIso X d ((affineModule X W).obj M) q) α β hαβ
  refine countableHomRank_of_injective _ hrank φ hφ fun r v ↦ ?_
  -- Constants act through the scalar endomorphisms of the analytic module.
  have h₁ : (pullback X d).map ((affineModule X W).map (algebraMap ℂ Γ(X.left, W) r • 𝟙 M)) =
      AnalyticLinearity.scalM N r :=
    AnalyticLinearity.pullback_map_eq_scalM _ r
      (AnalyticLinearity.tilde_pushforward_map_app W.2 M r)
  refine (hφ' _ _ (shiftSingleIso_naturality X d
    ((affineModule X W).map (algebraMap ℂ Γ(X.left, W) r • 𝟙 M)) q) v).trans ?_
  rw [h₁, Abelian.Ext.smul_eq_comp_mk₀, AnalyticLinearity.smul_id_eq]

/-- The analytic pullback of the residue module of a closed point has no cohomology in positive
degrees. -/
theorem subsingleton_hom_residue [SmoothOfRelativeDimension d X.hom] [IsProper X.hom]
    (W : X.left.affineOpens) (p : Ideal Γ(X.left, W)) (hp : p.IsMaximal) (m : ℕ) :
    Subsingleton ((derivedPullback X d).obj (algebraicUnit X) ⟶
      (derivedPullback X d).obj
        (((DerivedCategory.singleFunctor X.left.Modules 0).obj
          ((affineModule X W).obj (ModuleCat.of _ (Γ(X.left, W) ⧸ p))))⟦((m + 1 : ℕ) : ℤ)⟧)) := by
  let F := (affineModule X W).obj (ModuleCat.of _ (Γ(X.left, W) ⧸ p))
  have hflasque : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf _).obj ((pullback X d).obj F)) :=
    AnalyticResidueModule.isFlasque_pullback_residueModule (d := d) W.2 p
  have hext : Subsingleton (Abelian.Ext (SheafOfModules.unit (holomorphicRingSheaf X d))
      ((pullback X d).obj F) (m + 1)) :=
    MathlibExt.Algebra.Category.ModuleCat.FlasqueModules.subsingleton_ext_unit m _ hflasque
  have hhom := @Equiv.subsingleton _ _ (Abelian.Ext.homEquiv
    (X := SheafOfModules.unit (holomorphicRingSheaf X d)) (Y := (pullback X d).obj F)
    (n := m + 1)).symm hext
  let e₂ : (derivedPullback X d).obj
      (((DerivedCategory.singleFunctor X.left.Modules 0).obj F)⟦((m + 1 : ℕ) : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (AnalyticModules X d) 0).obj
        ((pullback X d).obj F))⟦((m + 1 : ℕ) : ℤ)⟧ :=
    ((derivedPullback X d).commShiftIso ((m + 1 : ℕ) : ℤ)).app _ ≪≫
      (shiftFunctor _ ((m + 1 : ℕ) : ℤ)).mapIso
        (((pullback X d).mapDerivedCategorySingleFunctor 0).app F)
  constructor
  intro f g
  rw [← cancel_epi (derivedUnitIso X d).inv, ← cancel_mono e₂.hom]
  exact hhom.elim _ _

/-- If an exact functor is surjective on the morphisms from `A` to `B`, then the induced functor on
derived categories is surjective on the morphisms of degree zero between them. -/
private theorem surjective_mapDerivedCategory_zero {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ]
    [PreservesFiniteColimits Φ] (A B : C) (h : ∀ g : Φ.obj A ⟶ Φ.obj B, ∃ s, Φ.map s = g) :
    Function.Surjective (fun f : (DerivedCategory.singleFunctor C 0).obj A ⟶
      ((DerivedCategory.singleFunctor C 0).obj B)⟦(0 : ℤ)⟧ ↦ Φ.mapDerivedCategory.map f) := by
  intro g
  let e := (shiftFunctorZero (DerivedCategory C) ℤ).app ((DerivedCategory.singleFunctor C 0).obj B)
  let a := Φ.mapDerivedCategorySingleFunctor 0
  obtain ⟨g₁, hg₁⟩ := (DerivedCategory.singleFunctor D 0).map_surjective
    ((a.app A).inv ≫ g ≫ Φ.mapDerivedCategory.map e.hom ≫ (a.app B).hom)
  obtain ⟨s, rfl⟩ := h g₁
  refine ⟨(DerivedCategory.singleFunctor C 0).map s ≫ e.inv, ?_⟩
  have h₁ : Φ.mapDerivedCategory.map ((DerivedCategory.singleFunctor C 0).map s) =
      g ≫ Φ.mapDerivedCategory.map e.hom := by
    have h₂ : Φ.mapDerivedCategory.map ((DerivedCategory.singleFunctor C 0).map s) ≫
        (a.app B).hom = (a.app A).hom ≫ (DerivedCategory.singleFunctor D 0).map (Φ.map s) :=
      a.hom.naturality s
    rw [hg₁, Iso.hom_inv_id_assoc] at h₂
    rw [← cancel_mono (a.app B).hom, h₂, Category.assoc]
  change Φ.mapDerivedCategory.map ((DerivedCategory.singleFunctor C 0).map s ≫ e.inv) = g
  rw [Functor.map_comp, h₁, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The residue field of a closed point of an affine open is comparable. -/
theorem comparable_residue [SmoothOfRelativeDimension d X.hom] [IsProper X.hom]
    (W : X.left.affineOpens) (p : Ideal Γ(X.left, W)) (hp : p.IsMaximal) :
    comparable X d ((DerivedCategory.singleFunctor X.left.Modules 0).obj
      ((affineModule X W).obj (ModuleCat.of _ (Γ(X.left, W) ⧸ p)))) := by
  refine (homBijective_iff _ _ _).2 fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    exact ⟨injective_map_zero X d W _, surjective_mapDerivedCategory_zero (pullback X d)
      (AffineModuleVanishing.unitModule X.left) _
      (AnalyticResidueModule.exists_pullback_map_eq (d := d) W.2 p)⟩
  · have h₁ := subsingleton_hom_affineModule X W (ModuleCat.of _ (Γ(X.left, W) ⧸ p)) n hn
    have h₂ : Subsingleton ((derivedPullback X d).obj (algebraicUnit X) ⟶
        (derivedPullback X d).obj (((DerivedCategory.singleFunctor X.left.Modules 0).obj
          ((affineModule X W).obj (ModuleCat.of _ (Γ(X.left, W) ⧸ p))))⟦n⟧)) := by
      rcases lt_or_gt_of_ne hn with hn | hn
      · exact subsingleton_hom_of_neg X d _ n hn
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by lia⟩
        exact subsingleton_hom_residue X d W p hp m
    exact ⟨fun f g _ ↦ h₁.elim f g, fun g ↦ ⟨0, h₂.elim _ _⟩⟩

/-- A finitely generated module extended from an affine open is comparable. -/
theorem comparable_affineModule [SmoothOfRelativeDimension d X.hom] [IsProper X.hom]
    (W : X.left.affineOpens) (M : ModuleCat.{0} Γ(X.left, W)) [Module.Finite Γ(X.left, W) M] :
    comparable X d ((DerivedCategory.singleFunctor X.left.Modules 0).obj
      ((affineModule X W).obj M)) := by
  let _ := functionsAlgebra X (W : X.left.Opens)
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherianRing Γ(X.left, W) := IsLocallyNoetherian.component_noetherian W
  exact homBijective_of_countableHomRank (derivedPullback X d) (algebraicUnit X)
    (affineModule X W ⋙ DerivedCategory.singleFunctor X.left.Modules 0)
    (exists_sub_constant_notMem X W)
    (fun S hS ↦ ⟨_, (affineModule_shortExact X W S hS).singleTriangle_distinguished⟩)
    (fun M _ n hn ↦ subsingleton_hom_affineModule X W M n hn)
    (fun M _ n hn ↦ subsingleton_hom_of_neg X d _ n hn)
    (fun M _ ↦ injective_map_zero X d W M)
    (fun p n _ _ _ ↦ countableHomRank_affineModule X d W _ n)
    (fun p hp ↦ comparable_residue X d W p hp) M

attribute [local instance_reducible] Scheme.affineOpens in
/-- The restriction of a finitely presented module to an affine open contained in a suitable
neighbourhood of a point, extended back, is comparable when the finitely generated modules extended
from affine opens are. -/
private theorem comparable_openExtension
    (h : ∀ (W : X.left.affineOpens) (M : ModuleCat.{0} Γ(X.left, W))
      [Module.Finite Γ(X.left, W) M],
      comparable X d ((DerivedCategory.singleFunctor X.left.Modules 0).obj
        ((affineModule X W).obj M)))
    (F : X.left.Modules) [SheafOfModules.IsFinitePresentation F] (U : X.left.Opens)
    (hU : ∀ {Y : Scheme.{0}} (f : Y ⟶ X.left) [IsOpenImmersion f], f.opensRange ≤ U →
      ∃ (I : Type) (_ : Finite I)
        (φ : (SheafOfModules.free.{0} I : Y.Modules) ⟶ F.restrict f), Epi φ)
    (W : X.left.affineOpens) (hW : (W : X.left.Opens) ≤ U) :
    comparable X d ((DerivedCategory.singleFunctor X.left.Modules 0).obj
      ((OpenExtension.openExtension W.2.fromSpec).obj F)) := by
  obtain ⟨I, hI, φ, hφ⟩ := hU W.2.fromSpec (by rwa [W.2.opensRange_fromSpec])
  have := FinitePresentationSections.isQuasicoherent_restrict F W.2.fromSpec
  have hN := FinitePresentationSections.finite_moduleSpecΓ (F.restrict W.2.fromSpec) φ
  have hiso := FinitePresentationSections.isIso_fromTildeΓ_restrict F W.2.fromSpec
  let e₁ : (affineModule X W).obj (moduleSpecΓFunctor.obj (F.restrict W.2.fromSpec)) ≅
      (Scheme.Modules.pushforward W.2.fromSpec).obj (F.restrict W.2.fromSpec) :=
    (Scheme.Modules.pushforward W.2.fromSpec).mapIso
      (@asIso _ _ _ _ (F.restrict W.2.fromSpec).fromTildeΓ hiso)
  let e := e₁ ≪≫ OpenExtension.openExtensionObjIso W.2.fromSpec F
  exact (comparable X d).prop_of_iso ((DerivedCategory.singleFunctor X.left.Modules 0).mapIso e)
    (h W _)

/-- A finitely presented module is comparable when the finitely generated modules extended from
affine opens are. -/
theorem comparable_of_affineModule [IsProper X.hom]
    (h : ∀ (W : X.left.affineOpens) (M : ModuleCat.{0} Γ(X.left, W))
      [Module.Finite Γ(X.left, W) M],
      comparable X d ((DerivedCategory.singleFunctor X.left.Modules 0).obj
        ((affineModule X W).obj M)))
    (F : X.left.Modules) [SheafOfModules.IsFinitePresentation F] :
    comparable X d ((DerivedCategory.singleFunctor X.left.Modules 0).obj F) := by
  have := isSeparated_of_isProper X
  choose U hxU hU using fun x ↦ FinitePresentationSections.exists_epi_free F x
  -- The affine opens contained in one of these neighbourhoods.
  let ι := {W : X.left.affineOpens // ∃ x, (W : X.left.Opens) ≤ U x}
  let f (W : ι) : Spec Γ(X.left, W.1) ⟶ X.left := W.1.2.fromSpec
  have hf (W : ι) : IsOpenImmersion (f W) := IsAffineOpen.isOpenImmersion_fromSpec W.1.2
  let T (W : ι) := OpenExtension.openExtension (f W)
  have hTadd (W : ι) : (T W).Additive := SectionExt.instAdditiveCut (f W)
  let G : ObjectProperty X.left.Modules := fun M ↦ ∀ W : ι,
    comparable X d ((DerivedCategory.singleFunctor X.left.Modules 0).obj ((T W).obj M))
  have hG : G.IsClosedUnderIsomorphisms := ⟨fun e hM W ↦ (comparable X d).prop_of_iso
    ((DerivedCategory.singleFunctor X.left.Modules 0).mapIso ((T W).mapIso e)) (hM W)⟩
  have hF : G F := fun W ↦ by
    obtain ⟨x, hx⟩ := W.2
    exact comparable_openExtension X d h F (U x) (hU x) W.1 hx
  have hsum (A B : X.left.Modules) (hA : G A) (hB : G B) : G (A ⊞ B) := by
    intro W
    let S := DerivedCategory.singleFunctor X.left.Modules 0
    have h₁ : PreservesBinaryBiproducts (T W) := preservesBinaryBiproducts_of_preservesBiproducts _
    have h₂ : PreservesBinaryBiproducts S := preservesBinaryBiproducts_of_preservesBiproducts _
    exact (comparable X d).prop_of_iso
      (S.mapIso ((T W).mapBiprod A B) ≪≫ S.mapBiprod _ _).symm
      ((comparable X d).ext_of_isTriangulatedClosed₂ _
        (Pretriangulated.binaryBiproductTriangle_distinguished _ _) (hA W) (hB W))
  have hT (W : ι) (M : X.left.Modules) (hM : G M) : G ((T W).obj M) := by
    intro W'
    obtain ⟨x, hx⟩ := W'.2
    let W'' : ι := ⟨⟨(W'.1 : X.left.Opens) ⊓ W.1, W'.1.2.inf W.1.2⟩, x, inf_le_left.trans hx⟩
    obtain ⟨e⟩ := OpenExtension.nonempty_openExtension_comp_iso (f W') (f W) (f W'') (by
      rw [W''.1.2.opensRange_fromSpec, W'.1.2.opensRange_fromSpec,
        W.1.2.opensRange_fromSpec]) M
    exact (comparable X d).prop_of_iso
      ((DerivedCategory.singleFunctor X.left.Modules 0).mapIso e).symm (hM W'')
  -- A finite list of these opens covers the scheme.
  obtain ⟨l, hl⟩ : ∃ l : List ι, ∀ x, ∃ W ∈ l, x ∈ (f W).opensRange := by
    have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
    choose V hV hxV hVU using fun x ↦ exists_isAffineOpen_mem_and_subset (hxU x)
    obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x ↦ (V x : Set X.left))
      fun x _ ↦ (V x).2.mem_nhds (hxV x)
    refine ⟨t.toList.map fun x ↦ ⟨⟨V x, hV x⟩, x, hVU x⟩, fun x ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    refine ⟨⟨⟨V y, hV y⟩, y, hVU y⟩, List.mem_map.2 ⟨y, Finset.mem_toList.2 hy, rfl⟩, ?_⟩
    rw [(hV y).opensRange_fromSpec]
    exact hxy
  let K := (HomologicalComplex.single X.left.Modules (ComplexShape.up ℤ) 0).obj F
  have hK (n : ℤ) : G (K.X n) := by
    by_cases hn : n = 0
    · subst hn
      exact G.prop_of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F).symm hF
    · intro W
      exact (comparable X d).prop_of_isZero (Functor.map_isZero _ ((T W).map_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 F n hn)))
  have hac := OpenExtension.acyclic_iteratedCone (fun W : ι ↦ Spec Γ(X.left, W.1)) f l hl K
  exact Q_obj_mem_of_iteratedCone T (fun W ↦ OpenExtension.openExtensionUnit (f W))
    (comparable X d) G hsum hT (fun W M hM ↦ hM W) l K 0 0 hK
    ((comparable X d).prop_of_isZero ((RightDerivedKInjective.isZero_Q_obj_iff _).2 hac))

/-- One finitely presented module is comparable. -/
theorem comparable_single [SmoothOfRelativeDimension d X.hom] [IsProper X.hom]
    (F : X.left.Modules) [SheafOfModules.IsFinitePresentation F] :
    comparable X d ((DerivedCategory.singleFunctor X.left.Modules 0).obj F) :=
  comparable_of_affineModule X d (fun W M _ ↦ comparable_affineModule X d W M) F

end MathlibExt.AlgebraicGeometry.CoherentHypercohomologyGAGA

namespace WantedExt.AlgebraicGeometry.CoherentHypercohomologyGAGAWanted

/-- GAGA for bounded coherent complexes: let $X$ be a scheme over $\mathbb{C}$ that is smooth of
relative dimension $d$ and proper, with a chosen complex manifold structure of dimension $d$ on its
complex points for which regular functions are holomorphic, and assume that the analytic pullback of
modules preserves finite limits. Then for every complex $K$ of $\mathcal{O}_X$-modules concentrated
in degrees $[a, b]$ with finitely presented terms, and every $n \in \mathbb{Z}$, the comparison map
from $\operatorname{Hom}(\mathcal{O}_X, K[n])$ to
$\operatorname{Hom}(\mathcal{O}_{X^{an}}, K^{an}[n])$ in the derived categories is bijective. -/
public theorem comparison_bijective
    (X : ComplexScheme) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom]
    [AnalyticManifold X d] [RegularFunctions X d]
    [PreservesFiniteLimits (pullback X d)]
    (K : CochainComplex X.left.Modules ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    [∀ i : ℤ, SheafOfModules.IsFinitePresentation (K.X i)] (n : ℤ) :
    Function.Bijective (comparison X d K n) :=
  MathlibExt.AlgebraicGeometry.CoherentHypercohomologyGAGA.comparison_bijective_of_comparable
    X d K (Q_obj_mem_of_bounded _ K a b fun i ↦
      MathlibExt.AlgebraicGeometry.CoherentHypercohomologyGAGA.comparable_single X d (K.X i)) n

end WantedExt.AlgebraicGeometry.CoherentHypercohomologyGAGAWanted
