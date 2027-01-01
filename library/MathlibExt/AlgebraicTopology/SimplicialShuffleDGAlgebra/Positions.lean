/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.Refinement
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.Shuffle
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShuffleCrossing

/-!
# The two descriptions of a shuffle

The subset of left steps determines a block shuffle and both of its simplex projections.
The permutation sign is `(-1)` raised to the inversion count: the number of right steps
preceding left steps, counted in pairs.
-/

public noncomputable section

namespace MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

open _root_.AlgebraicTopology
open EilenbergZilber (shuffleSignZ)
open EilenbergZilber.Shuffle (equivLeftPositions)

variable {p q : ℕ}

/-- Left-step positions count the increments of the left simplex projection. -/
lemma leftProjection_positions (s : EilenbergZilber.Shuffle p q) :
    leftProjection (equivLeftPositions s) = s.leftHom := rfl

/-- The complementary subset counts the increments of the right simplex projection. -/
lemma rightProjection_positions (s : EilenbergZilber.Shuffle p q) :
    rightProjection (equivLeftPositions s) = s.rightHom := by
  ext i
  change _ = ((s.rightPositions.val.filter fun j ↦ j.val < i.val).card : ℕ)
  rw [s.rightPositions_eq_compl]
  rfl

/-- The inversion exponent of the subset shuffle is the crossing count of the block shuffle. -/
lemma inversions_positions (s : EilenbergZilber.Shuffle p q) :
    inversions (equivLeftPositions s) = s.crossingNumber := by
  change inversionCount s.leftPositions.val = crossings s.leftPositions.val s.rightPositions.val
  rw [s.rightPositions_eq_compl]
  exact (crossings_compl _).symm

/-- Reindex the signed sum by permutations increasing on each block. -/
lemma rawShuffle_eq_sum {k : Type*} [CommRing k]
    (A : MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.SAlg k) (p q : ℕ)
    (x : A.obj (.op (.mk p))) (y : A.obj (.op (.mk q))) :
    rawShuffle A p q x y = ∑ s : EilenbergZilber.Shuffle p q, shuffleSignZ s •
      (A.map s.leftHom.op x * A.map s.rightHom.op y) := by
  unfold rawShuffle
  symm
  apply Fintype.sum_equiv (show EilenbergZilber.Shuffle p q ≃ Shuffle p q from equivLeftPositions)
  intro s
  erw [leftProjection_positions s, rightProjection_positions s, inversions_positions s,
    EilenbergZilber.Shuffle.shuffleSignZ_eq_neg_one_pow_crossingNumber]
  rw [← Int.cast_smul_eq_zsmul k]
  simp

end MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
