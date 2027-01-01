/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticAdicDiamondification
import MathlibExt.AlgebraicGeometry.AffineUntiltingFibration

/-!
# The marked-untilt formula for the raw diamond of an analytic adic space

The raw diamond presheaf of an analytic adic space `Y` is the left Kan extension along the tilting
functor of the presheaf that takes an affine untilt to the set of maps from its realization to `Y`.
As tilting is a fibration in groupoids up to isomorphism, the value of the Kan extension at an
affine perfectoid pair `P` of characteristic `p` is the set of isomorphism classes of untilts of `P`
with a map to `Y`.

Reference: P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343v4, Definition 15.5, p. 91,
which defines the diamond of `Y` by this formula.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.AnalyticDiamondification

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.AlgebraicGeometry.AnalyticTateAdicModels
open MathlibExt.AlgebraicGeometry.AnalyticAdicDiamondification

/-- Let $p$ be a prime, $R$ an affine realization, $Y$ an analytic adic space and $P$ an affine
perfectoid space. Then `classComparison` is a bijection from the isomorphism classes of marked
untilts of $P$ over $Y$ (an affine untilt with an isomorphism of its tilt with $P$ and a map from
its realization to $Y$) to the value at $P$ of the raw diamond presheaf of $Y$; it sends a class to
its image under the unit of the left Kan extension. -/
public theorem markedUntiltingFormula (p : ℕ) [Fact p.Prime]
    (R : AffineRealization p) (Y : AnalyticAdicSpace p) (P : Affine p) :
    Function.Bijective (classComparison (R := R) (Y := Y) P) := by
  have hT := tiltFunctor_isGroupoidFibration p
  have hE := (tiltFunctor p).op.isPointwiseLeftKanExtensionLeftKanExtensionUnit
    ((analyticMapsFunctor p R).obj Y) (op P)
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b fun a b h => ?_
    obtain ⟨i, hi, hi'⟩ := hT.exists_iso_of_eq hE a.tiltIso b.tiltIso (ULift.up a.map)
      (ULift.up b.map) h
    exact Quotient.sound ⟨i, hi, congrArg ULift.down hi'⟩
  · intro z
    obtain ⟨U, e, m, h⟩ := hT.exists_eq hE z
    exact ⟨Quotient.mk _ ⟨U, e, m.down⟩, h⟩

end WantedExt.AlgebraicGeometry.AnalyticDiamondification
