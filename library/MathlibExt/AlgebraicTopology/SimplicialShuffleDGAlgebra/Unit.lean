/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.Positions
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ShuffleUnit

/-!
# Units in the shuffle formula

The unique shuffle with an empty block pulls the other factor back along the identity.
The maps of a simplicial algebra preserve scalars.
-/

public noncomputable section

namespace MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

open _root_.CategoryTheory Opposite _root_.AlgebraicTopology
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open EilenbergZilber.Shuffle

variable {k : Type*} [CommRing k] (A : SAlg k)

/-- Shuffling with a scalar on the right is scalar multiplication. -/
lemma rawShuffle_scalar_right (p : ℕ) (x : A.obj (.op (.mk p))) (c : k) :
    rawShuffle A p 0 x (algebraMap k _ c) = c • x := by
  rw [rawShuffle_eq_sum, Fintype.sum_eq_single (rightUnitShuffle p) (fun s hs ↦
    (hs (eq_rightUnitShuffle s)).elim), rightUnitShuffle_sign, one_smul,
    rightUnitShuffle_leftHom]
  change A.map (𝟙 _) x * (A.map _).hom (algebraMap k _ c) = _
  rw [A.map_id, AlgHom.commutes]
  exact (Algebra.smul_def c x ▸ mul_comm _ _)

/-- Shuffling with a scalar on the left transports scalar multiplication to degree `0 + q`. -/
lemma rawShuffle_scalar_left (q : ℕ) (c : k) (y : A.obj (.op (.mk q))) :
    rawShuffle A 0 q (algebraMap k _ c) y =
      c • A.map (eqToHom (by rw [Nat.zero_add] : SimplexCategory.mk (0 + q) = .mk q)).op y := by
  rw [rawShuffle_eq_sum, Fintype.sum_eq_single (leftUnitShuffle q) (fun s hs ↦
    (hs (eq_leftUnitShuffle s)).elim), leftUnitShuffle_sign, one_smul, leftUnitShuffle_rightHom]
  change (A.map _).hom (algebraMap k _ c) * _ = _
  rw [AlgHom.commutes, Algebra.smul_def]

end MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
