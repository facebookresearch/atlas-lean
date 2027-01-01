/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.Product
import MathlibExt.AlgebraicTopology.SimplicialShuffleDGAlgebra.Matrix

/-!
# Associativity of normalized multiplication

On a pure triple tensor the associator only rebrackets. Injectivity of the normalized
coefficient map therefore reduces the associativity law to the shuffle identity on simplices.
-/

public noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex HomologicalComplex.NonpositiveTensor
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open scoped TensorProduct

namespace MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

universe u
variable {k : Type u} [CommRing k] (A : SAlg k)

/-- Every element in a strictly positive cochain degree is zero. -/
lemma positive_eq_zero {i : ℤ} (hi : 0 < i) (x : (normalizedComplex A).X i) : x = 0 :=
  (ModuleCat.subsingleton_of_isZero
    (CochainComplex.isZero_of_isStrictlyLE (nonpos (normalizedChain A)) 0 i hi)).elim x 0

private lemma assoc_apply {i j l n : ℤ} (h : i + j + l = n)
    (x : (normalizedComplex A).X i) (y : (normalizedComplex A).X j)
    (z : (normalizedComplex A).X l) :
    prodAt A h (prodAt A rfl x y) z = prodAt A (by omega) x (prodAt A rfl y z) := by
  by_cases hi : 0 < i
  · rw [positive_eq_zero A hi x]; simp [prodAt]
  by_cases hj : 0 < j
  · rw [positive_eq_zero A hj y]; simp [prodAt]
  by_cases hl : 0 < l
  · rw [positive_eq_zero A hl z]; simp [prodAt]
  let p := (-i).toNat
  let q := (-j).toNat
  let r := (-l).toNat
  have hp : -(p : ℤ) = i := by dsimp [p]; omega
  have hq : -(q : ℤ) = j := by dsimp [q]; omega
  have hr : -(r : ℤ) = l := by dsimp [r]; omega
  have hpq : -((p + q : ℕ) : ℤ) = i + j := by omega
  have hqr : -((q + r : ℕ) : ℤ) = j + l := by omega
  apply coeffAt_injective A (p := p + q + r) (by omega)
  rw [coeffAt_prodAt A h hpq hr rfl, coeffAt_prodAt A rfl hp hq rfl,
    coeffAt_prodAt A (show i + (j + l) = n by omega) hp hqr (Nat.add_assoc p q r).symm,
    coeffAt_prodAt A rfl hq hr rfl]
  exact shuffleAt_assoc A rfl rfl rfl _ _ _ _

/-- The shuffle multiplication is associative with respect to the cochain associator. -/
lemma shuffleMul_assoc : shuffleMul A ▷ normalizedComplex A ≫ shuffleMul A =
    (α_ (normalizedComplex A) (normalizedComplex A) (normalizedComplex A)).hom ≫
      normalizedComplex A ◁ shuffleMul A ≫ shuffleMul A := by
  ext n : 1
  apply mapBifunctor₁₂.hom_ext
  intro i j l h
  change i + j + l = n at h
  let X := normalizedComplex A
  rw [mapBifunctor₁₂.ι_eq_whiskerRight X X X i j l (i + j) n rfl h]
  simp only [comp_f, Category.assoc]
  rw [ι_ι_associator_hom_assoc X X X i j l (i + j) (j + l) n rfl rfl h (by omega)]
  rw [ι_whiskerRight_assoc, ι_whiskerLeft_assoc]
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro x y z
  exact assoc_apply A h x y z

end MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
