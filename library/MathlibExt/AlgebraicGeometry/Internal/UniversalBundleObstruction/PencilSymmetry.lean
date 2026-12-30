/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.PencilStableFamily

@[expose] public noncomputable section

/-!
# Cyclic symmetry of the kernel pencil
-/

namespace MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.LinearAlgebra.CyclicShiftMatrix.Internal

universe u
variable {I : Type} [Fintype I] [DecidableEq I] {R : Type u} [CommRing R]

-- A matrix acting on the two summands separately.
def paired (A : Matrix I I R) : Matrix (I ⊕ I) (I ⊕ I) R := Matrix.fromBlocks A 0 0 A

omit [DecidableEq I] in
private theorem paired_mul (A B : Matrix I I R) : paired A * paired B = paired (A * B) := by
  simp [paired, Matrix.fromBlocks_multiply]

omit [Fintype I] in
private theorem paired_one : paired (1 : Matrix I I R) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [paired, Matrix.one_apply]

-- The power of a matrix acting separately on the two summands.
theorem paired_pow (A : Matrix I I R) (m : ℕ) : paired A ^ m = paired (A ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, paired_one]
  | succ m ih => rw [pow_succ, ih, paired_mul, pow_succ]

omit [Fintype I] in
-- A scalar matrix acts by the same scalar on both summands.
theorem paired_scalar (a : R) : paired (a • (1 : Matrix I I R)) = a • 1 := by
  ext i j
  cases i <;> cases j <;> simp [paired, Matrix.one_apply]

variable {X : Scheme.{u}} {M N : X.Modules} {n : ℕ}

private theorem weight_add_map (a : Γ(X, ⊤)) (f g : M ⟶ N) :
    weightedMap a (f + g) = weightedMap a f + weightedMap a g := by
  ext W s
  change onOpen a W • (f.app W s + g.app W s) = onOpen a W • f.app W s + onOpen a W • g.app W s
  rw [smul_add]

private theorem weight_weight (a b : Γ(X, ⊤)) (f : M ⟶ N) :
    weightedMap a (weightedMap b f) = weightedMap (a * b) f := by
  have h := weightedMap_comp b a f (𝟙 N)
  rw [weightedMap_pre, Category.comp_id, Category.comp_id] at h
  exact h

private theorem move_weight (a b : Γ(X, ⊤)) (f : M ⟶ N) :
    weightedMap a (weightedMap b f) = weightedMap b (weightedMap a f) := by
  rw [weight_weight, weight_weight, mul_comm]

private theorem weight_ite (a : Γ(X, ⊤)) (f : M ⟶ N) (P : Prop) [Decidable P] :
    weightedMap a (if P then f else 0) = if P then weightedMap a f else 0 := by
  split
  · rfl
  · ext W s
    change onOpen a W • (0 : Γ(N, W)) = 0
    rw [smul_zero]

private theorem cycle_entry (F : Five M N) (a : Γ(X, ⊤)) (S D D' : Matrix (Fin n) (Fin n) Γ(X, ⊤))
    (h : S * D' = D * S) (i : Fin n) (j : Fin n ⊕ Fin n) :
    ∑ l, F.entry n S D' a l j ≫ weightedMap (S i l) (𝟙 N) =
      ∑ l, weightedMap (paired S l j) (𝟙 M) ≫ F.entry n S D a i l := by
  have h₁ (x y : Γ(X, ⊤)) (f : M ⟶ N) :
      weightedMap x (weightedMap a (weightedMap y f)) = weightedMap a (weightedMap (x * y) f) := by
    rw [move_weight x a, weight_weight x y]
  have h₂ (x y : Γ(X, ⊤)) (f : M ⟶ N) :
      weightedMap x (weightedMap a (weightedMap y f)) = weightedMap a (weightedMap (y * x) f) := by
    rw [h₁, mul_comm]
  have h₃ (A B : Matrix (Fin n) (Fin n) Γ(X, ⊤)) (j : Fin n) (f : M ⟶ N) :
      ∑ l, weightedMap a (weightedMap (A i l * B l j) f) =
        weightedMap a (weightedMap ((A * B) i j) f) := by
    simp only [weight_weight, Matrix.mul_apply, Finset.mul_sum]
    rw [weightedMap_sum]
  rw [Fintype.sum_sum_type]
  cases j with
  | inl j =>
    simp only [paired, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      weightedMap_zero, zero_comp, Finset.sum_const_zero, add_zero, Five.entry, Five.original,
      Five.variation, weightedMap_pre, weightedMap_post, Category.id_comp, Category.comp_id,
      weight_add_map, weight_ite, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    conv_lhs => simp only [h₁, h₃]
    conv_rhs => simp only [h₂, h₃]
  | inr j =>
    simp only [paired, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      weightedMap_zero, zero_comp, Finset.sum_const_zero, zero_add, Five.entry, Five.original,
      Five.variation, weightedMap_pre, weightedMap_post, Category.id_comp, Category.comp_id,
      weight_add_map, weight_ite, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    conv_lhs => simp only [h₁, h₃]
    conv_rhs => simp only [h₂, h₃]
    rw [h, ← Matrix.mul_assoc]

-- Multiplication by the shift intertwines the two pencils over the rescaled parameters.
theorem cycle_pencil [NeZero n] (F : Five M N) {ζ : Γ(X, ⊤)} (hz : ζ ^ n = 1)
    (u z : Γ(X, ⊤)) : F.pencil n ζ u (ζ * z) ≫ scalarArray N (shift u) =
      scalarArray M (paired (shift u)) ≫ F.pencil n ζ u z := by
  apply arrayMap_ext
  intro i j
  unfold Five.pencil scalarArray
  rw [Category.assoc, Category.assoc, arrayMap_comp_entry, arrayMap_comp_entry,
    mul_pow, hz, one_mul]
  exact cycle_entry _ _ _ _ _ (twistDiag_mul_shift hz u z).symm i j

-- Action of the shift by an isomorphism on the source of the pencil.
def sourceShift (n : ℕ) [NeZero n] (M : X.Modules) {u : Γ(X, ⊤)} (hu : IsUnit u) :
    copies (Fin n ⊕ Fin n) M ≅ copies (Fin n ⊕ Fin n) M :=
  scalarArrayIso M (paired (shift u)) (paired (shiftInv u (↑hu.unit⁻¹)))
    (by rw [paired_mul, shift_mul_shiftInv hu.mul_val_inv, paired_one])
    (by rw [paired_mul, shiftInv_mul_shift hu.mul_val_inv, paired_one])

-- Action of the shift by an isomorphism on the target of the pencil.
def targetShift (n : ℕ) [NeZero n] (M : X.Modules) {u : Γ(X, ⊤)} (hu : IsUnit u) :
    copies (Fin n) M ≅ copies (Fin n) M :=
  scalarArrayIso M (shift u) (shiftInv u (↑hu.unit⁻¹)) (shift_mul_shiftInv hu.mul_val_inv)
    (shiftInv_mul_shift hu.mul_val_inv)

end MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
