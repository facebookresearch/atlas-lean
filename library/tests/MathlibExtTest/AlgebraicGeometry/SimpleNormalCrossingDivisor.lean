/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SimpleNormalCrossingDivisor
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

/-! # Tests for simple normal crossing divisors and blow-up sequences

The empty blow-up satisfies the universal property of `IsBlowUp`, the empty family is a regular
system of parameters of a field, and the round-down and the total exceptional set compute as
expected on small examples. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CartierIdealModels
open MathlibExt.AlgebraicGeometry.SimpleNormalCrossingDivisor

namespace MathlibExtTest.AlgebraicGeometry.SimpleNormalCrossingDivisor

/-- The unit ideal, the ideal sheaf of the empty subscheme, is effective Cartier. -/
theorem isEffectiveCartier_top (X : Scheme.{0}) : IsEffectiveCartier (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨U, hU, hxU, -⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
      (show x ∈ (⊤ : X.Opens) from trivial)
  refine ⟨⟨U, hU⟩, hxU, 1, fun a b h => by simpa using h, ?_⟩
  simp

/-- The identity of `X` is the blow-up of the empty subscheme: every morphism to `X` factors
uniquely through it. -/
theorem isBlowUp_top_id (X : Scheme.{0}) : IsBlowUp (⊤ : X.IdealSheafData) (𝟙 X) := by
  refine ⟨by simpa using isEffectiveCartier_top X, fun T f _ => ⟨f, by simp, fun g hg => ?_⟩⟩
  simpa using hg

/-- The identity of `X` is an empty blow-up. -/
example (X : Scheme.{0}) : IsEmptyBlowUp (⊤ : X.IdealSheafData) (𝟙 X) :=
  ⟨isBlowUp_top_id X, rfl⟩

/-- The identity of `X` is a trivial blow-up. -/
example (X : Scheme.{0}) : IsTrivialBlowUp (⊤ : X.IdealSheafData) (𝟙 X) :=
  ⟨isBlowUp_top_id X, isEffectiveCartier_top X⟩

/-- The blow-up sequence of length `1` made of the empty blow-up of `X`. -/
def emptyBlowUpSequence (X : Scheme.{0}) : BlowUpSequence X :=
  .cons ⊤ (𝟙 X) (isBlowUp_top_id X) (.nil X)

example (X : Scheme.{0}) : (BlowUpSequence.nil X).length = 0 := rfl

example (X : Scheme.{0}) : (BlowUpSequence.nil X).totalExceptional = ∅ := rfl

example (X : Scheme.{0}) : (emptyBlowUpSequence X).length = 1 := rfl

/-- An empty blow-up adds nothing to the total exceptional set. -/
example (X : Scheme.{0}) : (emptyBlowUpSequence X).totalExceptional = ∅ := by
  simp [emptyBlowUpSequence, BlowUpSequence.totalExceptional, BlowUpSequence.proj,
    BlowUpSequence.top, Scheme.IdealSheafData.support_top]
  exact Set.union_self _

/-- The empty family is a regular system of parameters of a field: the maximal ideal is zero and
the Krull dimension is zero. -/
example (K : Type) [Field K] : IsRegularSystemOfParameters (R := K) (n := 0) ![] := by
  refine ⟨?_, ?_⟩
  · simp [IsLocalRing.maximalIdeal_eq_bot]
  · simp

open Function.locallyFinsuppWithin in
/-- The round-down of `(3/2) [x]` is `[x]`, and that of `-(1/2) [x]` is `-[x]`. -/
example (X : Scheme.{0}) [DecidableEq X] (x : X) :
    roundDown (single x (3 / 2 : ℚ)) = single x 1 ∧
      roundDown (single x (-1 / 2 : ℚ)) = single x (-1) := by
  refine ⟨?_, ?_⟩ <;>
  · ext y
    simp only [roundDown, mapRange_apply, single_apply]
    split_ifs <;> norm_num [Int.floor_eq_iff]

open Function.locallyFinsuppWithin in
/-- The prime divisor of a codimension-one point, with coefficient `1`, is a Weil divisor, and it
is effective. -/
example (X : Scheme.{0}) [DecidableEq X] (x : X) (hx : Order.coheight x = 1) :
    AlgebraicCycle.IsWeilDivisor (single x (1 : ℚ)) ∧ 0 ≤ single x (1 : ℚ) := by
  refine ⟨AlgebraicCycle.isWeilDivisor_single hx 1, fun y => ?_⟩
  simp only [single_apply]
  split_ifs <;> norm_num

/-- Pulling back along the identity, the empty blow-up is deleted: the sequence of length `0` is
obtained from the empty blow-up sequence of length `1`. -/
example (X : Scheme.{0}) :
    IsPullbackDeletingEmpty (𝟙 X) (emptyBlowUpSequence X) (BlowUpSequence.nil X) :=
  Or.inl ⟨by simp, 𝟙 X, IsPullback.of_horiz_isIso ⟨by simp⟩, rfl⟩

/-- Without deletion, a sequence of length `1` is not the pull-back of a sequence of length `0`. -/
example (X : Scheme.{0}) :
    ¬ IsPullbackAlong (𝟙 X) (emptyBlowUpSequence X) (BlowUpSequence.nil X) := fun h => h

/-- The pull-back of the empty blow-up sequence along any morphism is the empty sequence. -/
example {X Y : Scheme.{0}} (h : Y ⟶ X) :
    IsPullbackAlong h (BlowUpSequence.nil X) (BlowUpSequence.nil Y) :=
  trivial

end MathlibExtTest.AlgebraicGeometry.SimpleNormalCrossingDivisor
