/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AdelicPlaceFibre

/-! # Scalar and section formulas for all-place pullback -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry
open PlacewiseMetrizedLineModels AdelicCompletionOperations
open GenericSectionMaps ValuedLineFibres MetrizedLineOperationModels
open WantedExt.AlgebraicGeometry.AdelicCompletionOperations (allPlacePullback)
open scoped TensorProduct

variable {K : Type} [Field K] (A : AdelicField K) (X : Over (Spec (.of K)))
  (L : X.left.Modules) {Y : Over (Spec (.of K))} (f : Y ⟶ X) (v : A.places)
  (p : Point (A.completion v) (placeScheme A Y v))

-- The image of every residue element has its original completed norm.
example (a : (placeScheme A X v).left.residueField ((placeMap f v).left p.schemePoint)) :
    ‖completionUnit _ _ p ((placeMap f v).left.residueFieldMap p.schemePoint a)‖ =
      ‖completionUnit _ _ (mapPoint _ _ (placeMap f v) p) a‖ := by
  let F := (allPlacePullback A X L f).fibre v
  rw [← F.unit_normalized p a]
  exact F.isometry p _

-- Pass an arbitrary scalar and evaluated section through both equivalences.
example (U : (placeScheme A X v).left.Opens) (s : Γ(placeLine A X L v,U))
    (h : (placeMap f v).left p.schemePoint ∈ U)
    (a : CompletedResidue (A.completion v) (placeScheme A Y v) p) :
    let P := allPlacePullback A X L f
    let g := (placeMap f v).left
    letI := ((P.fibre v).embedding p).toAlgebra
    (P.lineFibre v).map p ((P.fibre v).comparison p
      (a ⊗ₜ evaluateSection _ _ _ s (mapPoint _ _ (placeMap f v) p) h)) =
      a • evaluateSection _ _ _
        ((placePullbackLine (L := L) f v).hom.app (g ⁻¹ᵁ U)
          (localPullbackSection g _ U (g ⁻¹ᵁ U) le_rfl s)) p h := by
  let P := allPlacePullback A X L f
  let g := (placeMap f v).left
  let := ((P.fibre v).embedding p).toAlgebra
  let t := localPullbackSection g (placeLine A X L v) U (g ⁻¹ᵁ U) le_rfl s
  have h₁ := (P.fibre v).section_normalized U s p h
  have h₂ := (P.lineFibre v).section_normalized (g ⁻¹ᵁ U) t p h
  have e := (congrArg ((P.lineFibre v).map p) h₁).trans h₂
  refine Eq.trans ?_ (congrArg (fun x ↦ a • x) e)
  rw [← map_smul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
