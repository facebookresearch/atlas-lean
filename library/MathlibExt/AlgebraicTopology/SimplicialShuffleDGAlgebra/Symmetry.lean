/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.Associativity

/-!
# Symmetry of normalized multiplication

For a simplicial commutative `k`-algebra over a commutative ring `k`, normalized shuffle
multiplication is graded-commutative: exchanging complementary blocks gives exactly the sign
of the cochain braiding on the homogeneous tensor summand.
-/

public noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex
open MathlibExt.DGSource MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open scoped TensorProduct

namespace MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

universe u
variable {k : Type u} [CommRing k] (A : SAlg k)

/-- Precomposing shuffle multiplication with the Koszul braiding does not change it. -/
lemma shuffleMul_comm : (β_ (normalizedComplex A) (normalizedComplex A)).hom ≫ shuffleMul A =
    shuffleMul A := by
  ext n : 1
  apply mapBifunctor.hom_ext
  intro i j h
  change i + j = n at h
  rw [comp_f, braiding_eq_koszulBraiding, koszulBraiding_hom, ι_koszulBraidingHom_assoc,
    koszulBraidingSummand_def, Linear.units_smul_comp]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  change (i * j).negOnePow • prodAt A (show j + i = n by omega) y x = prodAt A h x y
  by_cases hi : 0 < i
  · rw [positive_eq_zero A hi x]; simp [prodAt]
  by_cases hj : 0 < j
  · rw [positive_eq_zero A hj y]; simp [prodAt]
  let p := (-i).toNat
  let q := (-j).toNat
  have hp : -(p : ℤ) = i := by dsimp [p]; omega
  have hq : -(q : ℤ) = j := by dsimp [q]; omega
  have hn : -((p + q : ℕ) : ℤ) = n := by omega
  have hs : ((i * j).negOnePow : ℤ) = (-1 : ℤ) ^ (p * q) := by
    rw [← hp, ← hq, neg_mul_neg, ← Nat.cast_mul, Int.coe_negOnePow_natCast]
  apply coeffAt_injective A hn
  rw [Units.smul_def, map_zsmul, hs, ← Int.cast_smul_eq_zsmul k, Int.cast_pow,
    Int.cast_neg, Int.cast_one, coeffAt_prodAt A h hp hq rfl,
    coeffAt_prodAt A (show j + i = n by omega) hq hp (Nat.add_comm q p)]
  exact (shuffleAt_comm A rfl _ _).symm

end MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
