/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SolidGlobalCoefficientsIntegralSectionsDescent

/-!
# Descent of integral sections of untilts

The descent theorem gives the structural ring sheaf of the coefficient site, and integral sections
that agree on a v-cover of the affine test are equal.

Source: Anschuetz--Mann, arXiv:2403.01951v2, Theorems 1.1 and 4.7,
Definitions 2.3--2.4 and 4.2.
-/

namespace MathlibExtTest.AlgebraicGeometry.SolidGlobalCoefficientsIntegralSectionsDescent

open CategoryTheory
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
open MathlibExt.AlgebraicGeometry.PerfectoidSliceSites
open MathlibExt.Condensed.PerfectoidIntegralVSites
open WantedExt.AlgebraicGeometry.SolidGlobalCoefficients

variable (p : ℕ) [Fact p.Prime] (F : VSheaf p) (D : UntiltingDiagram p F)

noncomputable example : Sheaf (coefficientTopology F) RingCat.{1} :=
  integralRingSheaf D (integralSectionsDescent p F D)

/-- Integral sections over `(T, S)` that agree on the members of a v-cover of `T` are equal. -/
example {I : Type 1} {T : AffineTest p F} {U : I → AffineTest p F} (a : ∀ i, U i ⟶ T)
    (S : CompHaus.{0}) (ha : IsVCover p ((projection p F).obj T)
      (fun i ↦ (projection p F).obj (U i)) (fun i ↦ (projection p F).map (a i)))
    (x y : (integralPresheaf D ⋙ forget CommRingCat.{1}).obj (.op (T, S)))
    (h : ∀ i, (integralPresheaf D ⋙ forget CommRingCat.{1}).map
        (Quiver.Hom.op ((a i, 𝟙 S) : ((U i, S) : CondensedTest p F) ⟶ (T, S))) x =
      (integralPresheaf D ⋙ forget CommRingCat.{1}).map
        (Quiver.Hom.op ((a i, 𝟙 S) : ((U i, S) : CondensedTest p F) ⟶ (T, S))) y) : x = y := by
  have hs := (isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat.{1})).1
      (integralSectionsDescent p F D))
  have hcov : Sieve.ofArrows (fun i ↦ ((U i, S) : CondensedTest p F)) (fun i ↦ (a i, 𝟙 S)) ∈
      coefficientTopology F (T, S) := by
    rw [coefficientTopology, GrothendieckTopology.mem_sInf]
    exact fun J hJ ↦ hJ.1 I T U a S ha
  refine (hs _ hcov).isSeparatedFor.ext fun Y f hf ↦ ?_
  obtain ⟨i, m, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hf
  rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h i]

end MathlibExtTest.AlgebraicGeometry.SolidGlobalCoefficientsIntegralSectionsDescent
