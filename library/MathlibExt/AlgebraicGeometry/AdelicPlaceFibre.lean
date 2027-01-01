/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicCompletionOperations
import MathlibExt.AlgebraicGeometry.CompletedFibreIsomorphism
import MathlibExt.AlgebraicGeometry.PullbackFibreSkyscraper
import MathlibExt.AlgebraicGeometry.PullbackLocalFibre
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Pullback of completed fibres at all places

Let `f : Y ⟶ X` be a morphism of schemes over a field with an adelic structure, and
let `L` be a module sheaf on `X`. At each place, the induced map sends a valued point
`y` of the base change of `Y` to a valued point `x` of the base change of `X`. The
residue-field map extends by isometry to the completions. The scalar maps from the
local ring at `x` through the completed fields and through the local ring at `y` agree.
Cancelling the intermediate base changes reduces the fibre comparison for `L` to
the pullback formula for stalks.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule UniformSpace
open MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
open MathlibExt.AlgebraicGeometry.GenericSectionMaps
open MathlibExt.AlgebraicGeometry.ValuedLineFibres

namespace WantedExt.AlgebraicGeometry.AdelicCompletionOperations

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.BoundaryMetricCompletionModels
open MathlibExt.AlgebraicGeometry.RationalAdelicModelMetrics
open MathlibExt.AlgebraicGeometry.AdelicCompletionOperations

/-- For a given extension of the residue map, compare the fibres by
`cancelBaseChange` and `Scheme.Modules.pullbackStalkEquiv` and evaluate on sections. -/
private def compareFibre {k : Type} [NormedField k] {S T : Over (Spec (.of k))}
    (g : T ⟶ S) (M : S.left.Modules) (p : Point k T)
    (e : CompletedResidue k S (mapPoint k T g p) →+* CompletedResidue k T p)
    (he : ∀ a, e (completionUnit k S (mapPoint k T g p) a) =
      completionUnit k T p (g.left.residueFieldMap p.schemePoint a)) :
    letI := e.toAlgebra
    { E : CompletedResidue k T p ⊗[CompletedResidue k S (mapPoint k T g p)]
        MathlibExt.AlgebraicGeometry.ValuedLineFibres.Fibre k S M (mapPoint k T g p)
          ≃ₗ[CompletedResidue k T p] MathlibExt.AlgebraicGeometry.ValuedLineFibres.Fibre k T
            ((Scheme.Modules.pullback g.left).obj M) p //
      ∀ (U : S.left.Opens) (s : Γ(M,U)) (h : g.left p.schemePoint ∈ U),
        E ((1 : CompletedResidue k T p) ⊗ₜ evaluateSection k S M s (mapPoint k T g p) h) =
          evaluateSection k T _
            (localPullbackSection g.left M U (g.left ⁻¹ᵁ U) le_rfl s) p h } := by
  let q := mapPoint k T g p
  let R := S.left.presheaf.stalk q.schemePoint
  let A := T.left.presheaf.stalk p.schemePoint
  let H := CompletedResidue k T p
  let F := CompletedResidue k S q
  letI := e.toAlgebra
  letI : Algebra R A := (g.left.stalkMap p.schemePoint).hom.toAlgebra
  letI : Algebra R H := (e.comp (localScalarMap k S q)).toAlgebra
  letI : IsScalarTower R F H := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : IsScalarTower R A H := IsScalarTower.of_algebraMap_eq (S := A) fun r ↦
    (he (S.left.residue q.schemePoint r)).trans (congrArg (completionUnit k T p)
      (ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap g.left p.schemePoint) r))
  let E := Scheme.Modules.pullbackStalkEquiv g.left M p.schemePoint
  refine ⟨(cancelBaseChange R F H H (moduleStalk k S M q)).trans
    ((cancelBaseChange R A H H (moduleStalk k S M q)).symm.trans
      (LinearEquiv.baseChange A H _ _ E)), ?_⟩
  intro U s h
  unfold evaluateSection
  dsimp only [LinearEquiv.trans_apply]
  erw [cancelBaseChange_tmul R F H (1 : H) _ (1 : F), one_smul,
    cancelBaseChange_symm_tmul R A H (1 : H), LinearEquiv.baseChange_tmul A H]
  have hg := germ_localPullbackSection g.left M U (g.left ⁻¹ᵁ U) le_rfl s p.schemePoint h
  exact congrArg (fun m : moduleStalk k T ((Scheme.Modules.pullback g.left).obj M) p ↦
    (1 : H) ⊗ₜ[A] m) ((Scheme.Modules.pullbackStalkEquiv_tmul g.left M p.schemePoint U h s 1).trans
      ((one_smul _ _).trans hg.symm))

variable {K : Type} [Field K] (A : AdelicField K) (X : Over (Spec (.of K)))
  (L M : X.left.Modules) (B : EffectiveBoundary A X)

/-- Native base change fixes every residue-field unit and pulled-back section. -/
public def allPlacePullback {Y : Over (Spec (.of K))} (f : Y ⟶ X) :
    AllPlacePullback (A := A) (L := L) f where
  fibre v := by
    let g := placeMap (A := A) f v
    let T := placeScheme A Y v
    let S := placeScheme A X v
    let k := A.completion v
    let r (p : Point k T) : Residue k S (mapPoint k T g p) →+* Residue k T p :=
      (g.left.residueFieldMap p.schemePoint).hom
    have hr (p : Point k T) : Isometry (r p) :=
      (AddMonoidHomClass.isometry_iff_norm (r p)).2 fun _ ↦ rfl
    let e (p : Point k T) := Completion.mapRingHom (r p) (hr p).continuous
    have he (p : Point k T) (a : S.left.residueField (g.left p.schemePoint)) :
        e p (completionUnit k S (mapPoint k T g p) a) =
          completionUnit k T p (g.left.residueFieldMap p.schemePoint a) :=
      Completion.mapRingHom_coe (hr p).continuous (a : Residue k S (mapPoint k T g p))
    let E (p : Point k T) := compareFibre g (placeLine A X L v) p (e p) (he p)
    exact {
      embedding := e
      unit_normalized := he
      isometry := fun p ↦ (AddMonoidHomClass.isometry_iff_norm (e p)).1
        (Completion.isometry_mapRingHom (hr p))
      comparison := fun p ↦ (E p).val
      section_normalized := fun U s p h ↦ (E p).property U s h }
  lineFibre v := WantedExt.AlgebraicGeometry.MetrizedLineOperations.lineFibreIso _ _ _ _
    (placePullbackLine (L := L) f v)

end WantedExt.AlgebraicGeometry.AdelicCompletionOperations
