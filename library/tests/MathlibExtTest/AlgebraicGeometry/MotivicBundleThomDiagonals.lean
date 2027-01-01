/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MotivicBundleThomDiagonals

/-! The base diagonal is the only pointed map with its prescribed values, and on the zero section
its first coordinate is the given point of the base. Applying the parameterized diagonal after it
records the base coordinate twice. -/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels NisnevichTransferModels
open MotivicBundleModels PointedMotivicModels PointedMotivicQuotients
open MathlibExt.AlgebraicGeometry.GeneralMotivicBundleThom
open WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (X : SmoothScheme k) (M : X.scheme.left.Modules) (d : ℕ) (G : BundleGeometry X M d)
  (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ)

example (f : G.thom ⟶ smash (representedPointed X) G.thom)
    (hf : ∀ (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ) (e : U.unop ⟶ G.smoothTotal),
      (f.right.app U).app n (totalThomSection G n U e) =
        smashSection (representedPointed X) G.thom n U
          (representedSection X n U (e ≫ G.projection)) (totalThomSection G n U e)) :
    f = (native_bundle_thom_diagonals k X M d G).baseMap := by
  let Δ := native_bundle_thom_diagonals k X M d G
  let q := cofiberQuotient (representedMap G.complementInclusion)
  refine Under.UnderMorphism.ext (pushout.hom_ext ?_ ((Under.w f).trans (Under.w Δ.baseMap).symm))
  ext U n (_ | e)
  · exact congrArg (fun g ↦ (g.app U).app n PUnit.unit)
      ((Under.w (q ≫ f)).trans (Under.w (q ≫ Δ.baseMap)).symm)
  · exact (hf n U e.down).trans (Δ.baseNormalization n U e.down).symm

example (x : U.unop ⟶ X) :
    ((native_bundle_thom_diagonals k X M d G).baseMap.right.app U).app n
        ((G.zeroThom.right.app U).app n (representedSection X n U x)) =
      smashSection (representedPointed X) G.thom n U (representedSection X n U x)
        ((G.zeroThom.right.app U).app n (representedSection X n U x)) := by
  have h : G.zero ≫ G.projection = 𝟙 X := by
    apply Over.OverMorphism.ext
    change (G.total.zero ≫ G.totalIso.inv) ≫ G.totalIso.hom ≫ G.total.projection = _
    rw [Category.assoc, Iso.inv_hom_id_assoc, G.total.zero_projection]
    rfl
  refine ((native_bundle_thom_diagonals k X M d G).baseNormalization n U (x ≫ G.zero)).trans ?_
  rw [Category.assoc, h, Category.comp_id]
  rfl

example (e : U.unop ⟶ G.smoothTotal) :
    (((native_bundle_thom_diagonals k X M d G).map (representedPointed X)).right.app U).app n
        (((native_bundle_thom_diagonals k X M d G).baseMap.right.app U).app n
          (totalThomSection G n U e)) =
      smashSection (smash (representedPointed X) (representedPointed X)) G.thom n U
        (smashSection (representedPointed X) (representedPointed X) n U
          (representedSection X n U (e ≫ G.projection))
          (representedSection X n U (e ≫ G.projection))) (totalThomSection G n U e) := by
  rw [BundleThomDiagonals.baseNormalization, BundleThomDiagonals.normalization]
