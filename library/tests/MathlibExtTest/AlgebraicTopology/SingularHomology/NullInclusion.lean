/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.NullInclusion
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Zero
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Tactic

/-! # Boundary and endpoint tests for a null subspace inclusion -/

noncomputable section

open CategoryTheory Limits AlgebraicTopology AlgebraicTopology.NullInclusion

namespace NullInclusionTest

private def twoEnds : TopPair.{0} := TopPair.of (TopCat.coneBase (TopCat.sphere 0))
  (TopCat.coneBase_isEmbedding _)

private def toApex : TopCat.Homotopy twoEnds.map
    (TopCat.const (TopCat.conePoint (TopCat.sphere 0) PUnit.unit)) := by
  let A := TopCat.sphere.{0} 0
  let : Nonempty A := ⟨ULift.up (northPt 0)⟩
  exact (TopCat.coneContractingHomotopy A).comp (TopCat.Homotopy.refl (TopCat.coneBase A))

-- Cone on the two-point sphere: the oriented reduced generator, lifted into relative
-- degree one, has opposite endpoint coefficients. In particular the boundary is not zero,
-- unlike the boundary in the long exact sequence for a homotopy-retract pair.
private theorem oriented (G : AddCommGrpCat.{0}) : (sphereZeroReducedH0Iso.{0} G).inv ≫
    coneSection G twoEnds toApex 0 ≫ (relativeSingularBoundary _ G 0).app twoEnds ≫
    (sphereZeroH0Iso.{0} G).hom = -biprodSignedDiagonal G := by
  erw [← Category.assoc (coneSection G twoEnds toApex 0), section_boundary]
  exact sphereZeroReducedH0Iso_inv_ι_orientation G

private theorem boundary_ne_zero : (relativeSingularBoundary _ (AddCommGrpCat.of ℤ) 0).app twoEnds ≠
    0 := by
  let Z := AddCommGrpCat.of ℤ
  intro h
  have e := oriented Z
  erw [h, zero_comp, comp_zero] at e
  have eq := congrArg (· ≫ (biprod.fst : Z ⊞ Z ⟶ Z)) e
  rw [zero_comp, Preadditive.neg_comp, biprodSignedDiagonal_comp_fst] at eq
  have val := ConcreteCategory.congr_hom eq (1 : ℤ)
  change (0 : ℤ) = -1 at val; omega

-- Both hypotheses have topological content: this null inclusion has no homotopy
-- left inverse, since such an inverse would force its nonzero boundary to vanish.
example : ¬∃ r : twoEnds.fst ⟶ twoEnds.snd, Nonempty (TopCat.Homotopy (twoEnds.map ≫ r) (𝟙 _)) := by
  rintro ⟨r, ⟨hr⟩⟩
  let Z := AddCommGrpCat.of ℤ
  let F := (singularHomologyFunctor AddCommGrpCat.{0} 0).obj Z
  have inv : F.map twoEnds.map ≫ F.map r = 𝟙 _ :=
    (F.map_comp ..).symm.trans ((hr.congr_homologyMap_singularChainComplexFunctor Z 0).trans
      (F.map_id _))
  have : Mono (F.map twoEnds.map) := (SplitMono.mk (F.map r) inv).mono
  apply boundary_ne_zero; apply (cancel_mono (F.map twoEnds.map)).mp
  exact ((singularPairShortComplex_shortExact _ Z twoEnds).δ_comp 1 0 rfl).trans zero_comp.symm

-- Marking one point of the two-point sphere gives relative H₀ isomorphic to G, nonzero
-- when G is nontrivial. The inclusion is constant, yet the endpoint needs reduced *ambient*
-- homology; one cannot assume that the whole ambient space is path connected.
private def markedEnd : TopPair.{0} := TopPair.of
  (TopCat.const (X := TopCat.of PUnit) (Y := TopCat.sphere 0) (ULift.up (northPt 0)))
  (Topology.IsEmbedding.of_subsingleton _)

example (G : AddCommGrpCat.{0}) :
    Nonempty ((relativeSingularHomologyFunctor _ G 0).obj markedEnd ≅ G) := by
  have : Nonempty markedEnd.snd := ⟨PUnit.unit⟩
  have iso := isIso_zero G markedEnd (TopCat.Homotopy.refl markedEnd.map)
  exact ⟨(@asIso _ _ _ _ _ iso).symm ≪≫ sphereZeroReducedH0Iso.{0} G⟩

-- The nonemptiness condition in the degree-zero statement is essential: the point
-- relative to the empty set keeps its coefficient group, but its reduced H₀ is zero.
example : let P := TopPair.ofTopCat (TopCat.of PUnit.{1})
    ¬ IsIso ((reducedSingularHomologyι _ (AddCommGrpCat.of ℤ) 0).app P.fst ≫
      singularHomologyPairQuotientMap _ (AddCommGrpCat.of ℤ) P 0) := by
  intro P h
  let Z := AddCommGrpCat.of ℤ
  let e := @asIso _ _ _ _ _ h
  have z := isZero_reducedSingularHomology_punit AddCommGrpCat.{0} Z 0
  have rel := z.of_iso e.symm
  have : IsEmpty P.snd := inferInstanceAs (IsEmpty PEmpty)
  let f := singularHomologyEmptyPairObjIso AddCommGrpCat.{0} Z P 0
  have zero := rel.of_iso f
  let t := (TopCat.of PUnit.{1}).singularHomology₀ε Z
  have : IsIso t := inferInstanceAs (IsIso ((TopCat.of PUnit.{1}).singularHomology₀ε Z))
  have tr := AddCommGrpCat.subsingleton_of_isZero (zero.of_iso (asIso t).symm)
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (tr.elim _ _)

end NullInclusionTest
