/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicCurveResidue
import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyFunctionFieldFinite

/-!
# The curve-field criterion for the cubic

Over algebraically closed `k`, pass from algebraicity over the generic first coordinate to
algebraicity over any nonscalar element of `CubicField a`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open WeierstrassCurve IntermediateField

variable {k B : Type} [Field k] [IsAlgClosed k] [Field B] [Algebra k B]

private theorem curve_of_algebraic {x : B} (h : Algebra.IsAlgebraic k⟮x⟯ B) : CurveField k B := by
  have h₀ : Algebra.IsAlgebraic (Algebra.adjoin k {x}) B := isAlgebraic_adjoin_iff_top.mp h
  have hle : Algebra.trdeg k B ≤ Cardinal.mk Unit := by
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({x} : Set B)
  intro t ht
  have htr : Transcendental k t := by
    intro ha
    have hA := isAlgebraic_adjoin_simple ha.isIntegral
    have hmem := mem_adjoin_simple_self k t
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic k⟮t⟯, mem_bot] at hmem
    obtain ⟨b, hb⟩ := hmem
    exact ht b hb.symm
  have hi : AlgebraicIndependent k (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr htr
  have hgen := (hi.isTranscendenceBasis_of_trdeg_le_of_finite hle).isAlgebraic_field
  rwa [Set.range_const] at hgen

/-- Over an algebraically closed field `k`, `CubicField a` is algebraic over `k⟮t⟯` for every
nonscalar element `t` of that field. -/
theorem cubic_curve (a : k) : CurveField k (CubicField a) := by
  apply curve_of_algebraic (x := Affine.genericX (model a) k)
  exact Isogeny.isAlgebraic_adjoin_genericX (model a)

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
