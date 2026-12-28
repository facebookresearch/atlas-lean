/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AdelicCompletionOperationsAllPlaceIso

/-!
# Transporting evaluated local sections at a place

At a point lying over the open on which a section is defined, transport along a composite
agrees with successive transport, and inverse transport recovers the original section value.
On the trivial line over `Spec ℚ`, identity transport fixes the value of the unit section.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open PlacewiseMetrizedLineModels RationalAdelicModelMetrics ValuedLineFibres
open WantedExt.AlgebraicGeometry.AdelicCompletionOperations (allPlaceIso)

variable {K : Type} [Field K] (A : AdelicField K) (X : Over (Spec (.of K))) (L M : X.left.Modules)
  (e : L ≅ M) (v : A.places) (p : Point (A.completion v) (placeScheme A X v))
  (U : X.left.Opens) (s : Γ(L, U)) (hp : placeProjection A X v p.schemePoint ∈ U)

-- Transport along two isomorphisms agrees on germs with transport along their composite.
example {N : X.left.Modules} (d : M ≅ N) :
    (allPlaceIso A X M N d).map v p ((allPlaceIso A X L M e).map v p
      (evaluateSection _ _ _ (placeSection U s v) p hp)) =
    (allPlaceIso A X L N (e ≪≫ d)).map v p (evaluateSection _ _ _ (placeSection U s v) p hp) := by
  rw [(allPlaceIso A X L M e).normalized, (allPlaceIso A X M N d).normalized,
    (allPlaceIso A X L N (e ≪≫ d)).normalized]
  rfl

-- Transport in reverse recovers the value of the original section on the same open.
example : ((allPlaceIso A X L M e).map v p).symm
    (evaluateSection _ _ _ (placeSection U (e.hom.app U s) v) p hp) =
      evaluateSection _ _ _ (placeSection U s v) p hp := by
  rw [← (allPlaceIso A X L M e).normalized, LinearEquiv.symm_apply_apply]

private noncomputable abbrev rationalPoint : Over (Spec (.of ℚ)) := Over.mk (𝟙 _)
private noncomputable abbrev trivialLine :=
  CoherentCurveLinearSeries.structureModule rationalPoint.left

-- On the trivial line on Spec ℚ, identity transport fixes the value of the unit section.
example (A : AdelicField ℚ) (v : A.places)
    (p : Point (A.completion v) (placeScheme A rationalPoint v)) :
    let z := evaluateSection _ _ (placeLine A rationalPoint trivialLine v)
      (placeSection (L := trivialLine) ⊤ (1 : Γ(rationalPoint.left, ⊤)) v) p trivial
    (allPlaceIso A rationalPoint trivialLine trivialLine (Iso.refl _)).map v p z = z := by
  exact (allPlaceIso A rationalPoint trivialLine trivialLine (Iso.refl _)).normalized ⊤
    (1 : Γ(rationalPoint.left, ⊤)) v p trivial
