/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.BettiKunneth
import Mathlib.Topology.UnitInterval

/-!
# Tests for the Künneth isomorphism in Betti cohomology

The Künneth map of two smooth projective varieties is used through its values on pure tensors and
its bijectivity. The topological statement is tested on the projections of a product of compact
Hausdorff spaces, with the unit interval as a space of cohomological dimension at most one. The
topology of complex points is tested on the point `Spec ℂ`.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.BettiKunneth

open _root_.CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry
open PerverseSheaves ComplexAnalytification BettiRealization BettiFunctoriality
open BettiMotiveRealization
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

section SmoothProjective

variable (X Y : SmoothObject)

/-- The Künneth map is bijective in every degree. -/
example (n : ℤ) : Function.Bijective (kunnethMap X Y n) :=
  WantedExt.AlgebraicGeometry.ChowBettiRealizationWanted.kunneth_bijective X Y n

/-- Every class of the product has exactly one Künneth decomposition. -/
example (n : ℤ) (x : Cohomology (space (product X Y)) n) : ∃! α, kunnethMap X Y n α = x :=
  (WantedExt.AlgebraicGeometry.ChowBettiRealizationWanted.kunneth_bijective X Y n).existsUnique x

/-- If `Y` has no cohomology in degrees at most `n`, then the product has none in degree `n`. -/
example (n : ℤ) (h : ∀ j : ℤ, j ≤ n → ∀ b : Cohomology (space Y.scheme) j, b = 0)
    (x : Cohomology (space (product X Y)) n) : x = 0 := by
  obtain ⟨α, rfl⟩ :=
    (WantedExt.AlgebraicGeometry.ChowBettiRealizationWanted.kunneth_bijective X Y n).2 x
  have hα : α = 0 := by
    funext i
    change α i = 0
    induction α i with
    | tmul a b => rw [h _ (by omega) b, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [hα, map_zero]

end SmoothProjective

section Topological

open MathlibExt.AlgebraicGeometry.BettiKunneth

attribute [local instance high] CategoryTheory.Abelian.toPreadditive

/-- The product of two topological spaces. -/
private def prodSpace (X Y : TopCat.{0}) : TopCat.{0} := TopCat.of (X × Y)

private def fstMap (X Y : TopCat.{0}) : prodSpace X Y ⟶ X := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

private def sndMap (X Y : TopCat.{0}) : prodSpace X Y ⟶ Y := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

/-- The projections of a product of Hausdorff spaces satisfy the hypothesis on fibres. -/
private theorem hasFibreSections_prod (X Y : TopCat.{0}) [T2Space X] [T2Space Y] :
    HasFibreSections (fstMap X Y) (sndMap X Y) where
  exists_section y := by
    let s : X ⟶ prodSpace X Y := TopCat.ofHom ⟨fun x => (x, y), by fun_prop⟩
    refine ⟨s, rfl, ?_, ?_⟩
    · exact Function.LeftInverse.isClosedEmbedding (f := (Prod.fst : X × Y → X)) (fun _ => rfl)
        continuous_fst s.hom.continuous
    · ext p
      exact ⟨by rintro ⟨x, rfl⟩; rfl, fun h => ⟨p.1, Prod.ext rfl h.symm⟩⟩

/-- The unit interval. -/
private def interval : TopCat.{0} := TopCat.of unitInterval

private instance compactSpace_interval : CompactSpace interval :=
  inferInstanceAs (CompactSpace unitInterval)

private instance t2Space_interval : T2Space interval := inferInstanceAs (T2Space unitInterval)

/-- On the unit interval, no sheaf has cohomology above degree one. -/
private theorem noCohAbove_interval (F : RationalSheaf interval) : NoCohAbove F 1 :=
  noCohAbove_of_local_coordinates (fun _ => ⟨⊤, trivial,
    ⟨fun z _ => (show unitInterval from z.1).1,
      continuous_pi fun _ => continuous_subtype_val.comp continuous_subtype_val⟩,
    fun _ _ h => Subtype.ext (Subtype.ext (congrFun h 0))⟩) F

/-- The Künneth isomorphism for the product of the unit interval with a compact Hausdorff space. -/
example (Y : TopCat.{0}) [CompactSpace Y] [T2Space Y] (n : ℤ) :
    Function.Bijective (cupMap ℚ (pb (fstMap interval Y)).mapDerivedCategory
      (pb (sndMap interval Y)).mapDerivedCategory (unitIso _ (unitPb _)) (unitIso _ (unitPb _))
      1 n) :=
  have : CompactSpace (prodSpace interval Y) := inferInstanceAs (CompactSpace (interval × Y))
  have : T2Space (prodSpace interval Y) := inferInstanceAs (T2Space (interval × Y))
  (hasFibreSections_prod interval Y).bijective_cupMap (noCohAbove_interval _) n

end Topological

section ComplexPoints

open _root_.AlgebraicGeometry

private abbrev point : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))

/-- The complex points of `Spec ℂ` form a compact Hausdorff space. -/
example : CompactSpace (space point) :=
  MathlibExt.AlgebraicGeometry.BettiKunneth.compactSpace_of_isProper (𝟙 _)

example : T2Space (space point) :=
  MathlibExt.AlgebraicGeometry.BettiKunneth.t2Space_of_isSeparated (𝟙 _)

/-- Affine opens of a complex scheme give open subsets of its complex points. -/
example (X : Over (Spec (.of ℂ))) (U : X.left.Opens) :
    Topology.IsOpenEmbedding (spaceMap (Over.homMk U.ι rfl : Over.mk (U.ι ≫ X.hom) ⟶ X)) :=
  have : IsOpenImmersion (Over.homMk U.ι rfl : Over.mk (U.ι ≫ X.hom) ⟶ X).left :=
    inferInstanceAs (IsOpenImmersion U.ι)
  MathlibExt.AlgebraicGeometry.BettiKunneth.isOpenEmbedding_spaceMap _

end ComplexPoints

end MathlibExtTest.AlgebraicGeometry.BettiKunneth
