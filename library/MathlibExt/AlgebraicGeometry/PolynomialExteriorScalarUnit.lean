/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedResolvedExteriorDiagrams
public import MathlibExt.AlgebraicGeometry.DerivedUniversalAffineSplittingMaps
import MathlibExt.Algebra.Homology.QuasiIsoElements
import MathlibExt.AlgebraicTopology.DoldKan.QuasiIso
import MathlibExt.AlgebraicTopology.SimplicialObject.WeakEquivalenceHomology
import MathlibExt.CategoryTheory.DGScalarExtensionUnit
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# The scalar extension unit of the polynomial exterior span

For the exterior coefficient span of a polynomial algebra diagram over the affine parameters of a
derived stack, the unit of derived extension of scalars along the augmentation of the diagram is an
objectwise quasi-isomorphism. More generally, a trivial fibration of simplicial algebras induces a
quasi-isomorphism of normalized complexes, and the unit of derived extension of scalars along it is
a quasi-isomorphism on cofibrant modules.
-/

set_option backward.isDefEq.respectTransparency false

public noncomputable section

namespace WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
open MathlibExt.AlgebraicGeometry.DerivedUniversalAffineSplittingMaps
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalSectionBaseChange
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
open MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
open MathlibExt.AlgebraicGeometry.DerivedResolvedExteriorDiagrams
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

universe u

variable {k : Type u} [CommRing k]

/-- A trivial fibration of simplicial algebras induces a quasi-isomorphism of normalized
complexes. -/
private theorem quasiIso_normalizedMap {A B : SAlg k} (f : A ⟶ B)
    (hf : IsAlgebraTrivialFibration f) : QuasiIso (normalizedMap f) := by
  let G := forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}
  let g : A ⋙ toModules k ⟶ B ⋙ toModules k := Functor.whiskerRight f (toModules k)
  let h := ((SimplicialObject.whiskering _ _).obj G).map g
  have h₁ : QuasiIso ((AlgebraicTopology.alternatingFaceMapComplex _).map h) :=
    AlgebraicTopology.SimplicialAbelianGroup.quasiIso_alternatingFaceMapComplex_map h hf.1 hf.2
  have h₂ : QuasiIso ((AlgebraicTopology.alternatingFaceMapComplex _).map g) := by
    rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ G]
    let e := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso G
    exact (quasiIso_iff_of_arrow_mk_iso _ ((AlgebraicTopology.alternatingFaceMapComplex _).map h)
      (Arrow.isoMk (e.app _) (e.app _) (e.hom.naturality g).symm)).2 h₁
  have h₃ := SimplicialObject.quasiIso_normalizedMap_of_alternatingMap g h₂
  exact (HomologicalComplex.quasiIso_extendMap_iff _ (ComplexShape.embeddingUpIntLE 0)).2 h₃

/-- Lifting coefficients to a larger universe preserves quasi-isomorphisms. -/
private theorem quasiIso_largeCochainLift {K L : Cochains k} (φ : K ⟶ L) [QuasiIso φ] :
    QuasiIso ((largeCochainLift k).map φ) := by
  rw [quasiIso_iff]
  intro n
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, n = i + 1 := ⟨n - 1, by omega⟩
  obtain ⟨inj, surj⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff φ i (i + 1) (i + 1 + 1)
    (by simp) (by simp)).1 inferInstance
  rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ i (i + 1) (i + 1 + 1) (by simp) (by simp)]
  constructor
  · intro v hv w hw
    obtain ⟨u, hu⟩ := inj v.down (congrArg ULift.down hv) w.down (congrArg ULift.down hw)
    exact ⟨ULift.up u, congrArg ULift.up hu⟩
  · intro v hv
    obtain ⟨u, w, hu, hw⟩ := surj v.down (congrArg ULift.down hv)
    exact ⟨ULift.up u, ULift.up w, congrArg ULift.up hu, congrArg ULift.up hw⟩

/-- The unit of derived extension of scalars along a trivial fibration is a quasi-isomorphism. -/
private theorem quasiIso_exteriorScalarUnit (N : ShuffleAlgebraFunctor k) {A B : SAlg k}
    (f : A ⟶ B) (hf : IsAlgebraTrivialFibration f) (R : RestrictionModel (coefficientMap N f))
    (S : ExtensionModel (coefficientMap N f) R)
    (P : DGDerivedModules k (coefficientCategory N A)) :
    QuasiIso (exteriorScalarUnit f R S P) := by
  have hN : QuasiIso (N.functor.map f).hom := by
    have := quasiIso_normalizedMap f hf
    have h : QuasiIso ((N.functor.map f).hom ≫ (N.model B).complexIso.hom) := by
      rw [N.map_eq f]; infer_instance
    exact quasiIso_of_comp_right _ (N.model B).complexIso.hom
  have := MathlibExt.CategoryTheory.DGScalarExtensionUnit.quasiIso_unit (coefficientMap N f)
    PUnit.unit R S P (fun _ => hN) (closedModuleMap (S.unit P) (S.unit_closed P))
    (congrArg Subtype.val ((DGFunctor.homEquivDGCycles k _ _).apply_symm_apply _))
  unfold exteriorScalarUnit
  infer_instance

/-- The actual extension unit is compared independently of eta or any global endpoint. -/
theorem native_polynomial_exterior_scalar_unit_quasiIso (k : Type u) [CommRing k]
    [Algebra ℚ k] (Q : AlgebraReplacementFunctor k) (N : ShuffleAlgebraFunctor k)
    (D : AffineDRSystem Q) (X : DerivedStack Q)
    (P : PolynomialAlgebraDiagram Q (affineParameterPrestack Q X.functor))
    (S : PolynomialExteriorSpan (N := N) D P) : ∀ j, QuasiIso (S.scalarUnit.app j) := by
  intro j
  have := quasiIso_exteriorScalarUnit N (P.augmentation.app j) (P.trivialFibration j)
    (S.restriction j) (S.extension j) (S.modules j).exterior.module
  have := quasiIso_largeCochainLift (exteriorScalarUnit (P.augmentation.app j) (S.restriction j)
    (S.extension j) (S.modules j).exterior.module)
  rw [S.scalarUnit_normalized j]
  infer_instance

end WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted
