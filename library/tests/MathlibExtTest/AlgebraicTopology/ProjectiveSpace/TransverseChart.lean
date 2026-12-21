/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ProjectiveSpace.TransverseChart

/-! # Tests for the projective coordinate slice -/

open Set Projectivization Projectivization.TransverseChart CategoryTheory
open AlgebraicTopology HomologicalComplex
open scoped LinearAlgebra.Projectivization

-- The two lines in CP² really do extend beyond the common affine chart. The point [0:1:0]
-- lies on the first projective line but not on the second, and has no affine coordinates.
example : ∃ p : ℙ ℂ (ℂ × ℂ × ℂ), p ∈ planeV ℂ ℂ ∧ p ∉ planeW ℂ ℂ ∧ p ∉ domain (ℂ × ℂ) := by
  let v : ℂ × ℂ × ℂ := (0, 1, 0)
  have hv : v ≠ 0 := fun e => one_ne_zero (congrArg (fun z : ℂ × ℂ × ℂ => z.2.1) e)
  refine ⟨mk ℂ v hv, rfl, one_ne_zero, ?_⟩
  exact fun h => (mk_mem_affineOpen ..).mp h rfl

-- In the affine chart this is a genuine normal slice, not the support itself. At the mixed
-- point [1:1:1], retracting to the slice gives [1:1:0]. The image is still off the support.
example :
    let e := sliceEquiv ℂ ℂ
    let p := (chart (ℂ × ℂ)).symm (1, 1)
    let q := TopPair.Hom.fst e.hom (TopPair.Hom.fst e.inv p)
    q ≠ p ∧ q.1 ∈ planeV ℂ ℂ ∧ q.1 ∉ planeW ℂ ℂ := by
  intro e p q
  have hp : chart (ℂ × ℂ) p = (1, 1) := (chart _).apply_symm_apply _
  have hq : q = (chart (ℂ × ℂ)).symm (1, 0) := by
    dsimp only [q, e]
    rw [sliceEquiv_hom]
    exact (slice_apply ℂ ℂ _).trans (congrArg (fun v : ℂ => (chart (ℂ × ℂ)).symm (v, 0))
      ((sliceEquiv_inv_apply ℂ ℂ p).trans (congrArg Prod.fst hp)))
  rw [hq]
  refine ⟨?_, (chart_planes ℂ ℂ (1, 0)).1.mpr rfl, fun h => ?_⟩
  · intro heq
    have h := (congrArg (chart (ℂ × ℂ)) heq).trans hp
    rw [Homeomorph.apply_symm_apply] at h
    exact zero_ne_one (congrArg Prod.snd h)
  · exact one_ne_zero ((chart_planes ℂ ℂ (1, 0)).2.mp h)

-- In the complex dimensions i and j of Hatcher's diagram, the map is the pullback along the
-- displayed slice: every integral degree-2i class of the punctured pair has exactly one lift.
example (i j : ℕ) :
    let f := (relativeSingularChainFunctor.{0} AddCommGrpCat.{0} singularIntegralCoefficients).map
      (slice (Fin i → ℂ) (Fin j → ℂ))
    let res := homologyMap ((homCochainComplexFunctor AddCommGrpCat (AddCommGrpCat.of ℤ)).map f.op)
      (2 * i)
    ∀ a, ∃! b, res b = a := by
  intro f res a
  have : IsIso res := isIso_relativeCohomology_slice (Fin i → ℂ) (Fin j → ℂ)
    (AddCommGrpCat.of ℤ) (2 * i)
  exact (ConcreteCategory.bijective_of_isIso res).existsUnique a
