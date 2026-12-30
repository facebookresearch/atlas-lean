/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.AdjoinRoot
import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianFamilyTaylor

open scoped ContDiff TensorProduct
open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers

noncomputable section

namespace CartesianFamilyTaylorTest

local notation "E" => EuclideanSpace ℝ (Fin 1)
private abbrev S := smoothFunctions E
local notation "P" => Polynomial ℝ
local notation "X" => (Polynomial.X : P)

private abbrev Coeff (k : ℕ) := AdjoinRoot (X ^ (k + 1))
private abbrev axis (k : ℕ) : Coeff k := AdjoinRoot.root (X ^ (k + 1))
private abbrev J : Ideal P := Ideal.span {X}

private def evZero : P →ₐ[ℝ] ℝ := Polynomial.aeval (0 : ℝ)

private theorem ker_evZero : RingHom.ker evZero.toRingHom = J := by
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
    Polynomial.coeff_zero_eq_aeval_zero]
  rfl

private theorem span_pow (k : ℕ) : (Ideal.span {X ^ (k + 1)} : Ideal P) = J ^ (k + 1) :=
  (Ideal.span_singleton_pow X (k + 1)).symm

private theorem eval_kills (k : ℕ) :
    (Ideal.span {X ^ (k + 1)} : Ideal P) ≤ RingHom.ker evZero.toRingHom := by
  rw [span_pow, ker_evZero]
  have h : J ^ (k + 1) ≤ J ^ 1 := Ideal.pow_le_pow_right (by omega)
  simpa only [pow_one] using h

private def aug (k : ℕ) : Coeff k →ₐ[ℝ] ℝ :=
  Ideal.Quotient.liftₐ _ evZero (fun _ h ↦ eval_kills k h)

private theorem aug_nilpotent (k : ℕ) : RingHom.ker (aug k).toRingHom ^ (k + 1) = ⊥ := by
  have hker : RingHom.ker (aug k).toRingHom =
      J.map (Ideal.Quotient.mk (Ideal.span {X ^ (k + 1)})) := by
    rw [← ker_evZero]
    exact Ideal.ker_quotient_lift evZero.toRingHom (eval_kills k)
  rw [hker]
  change (J.map (Ideal.Quotient.mk (Ideal.span {X ^ (k + 1)}))) ^ (k + 1) =
    (⊥ : Ideal (P ⧸ Ideal.span {X ^ (k + 1)}))
  rw [← Ideal.map_pow, ← span_pow]
  exact Ideal.map_quotient_self _

@[simp] private theorem aug_axis (k : ℕ) : aug k (axis k) = 0 := by
  change evZero X = 0
  exact Polynomial.aeval_X _

private def powerBasis (k : ℕ) : PowerBasis ℝ (Coeff k) :=
  AdjoinRoot.powerBasis' ((Polynomial.monic_X (R := ℝ)).pow (k + 1))

private theorem axis_squared_ne_zero : axis 2 ^ 2 ≠ 0 := by
  have he : axis 2 ^ 2 = AdjoinRoot.mk (X ^ (2 + 1)) (X ^ 2) :=
    ((AdjoinRoot.mk (X ^ (2 + 1))).map_pow X 2).symm
  intro hz
  have h := AdjoinRoot.mk_eq_zero.mp (he ▸ hz)
  have hn := Polynomial.natDegree_le_of_dvd h (pow_ne_zero _ Polynomial.X_ne_zero)
  norm_num only [Polynomial.natDegree_X_pow] at hn

private abbrev coordinate : S := increment (0 : E) 0

-- The nilpotent offset is constant, but the reduced coordinate is the parameter itself.
private def tuple (k : ℕ) : Fin 1 → S ⊗[ℝ] Coeff k :=
  fun _ ↦ coordinate ⊗ₜ[ℝ] (1 : Coeff k) + (1 : S) ⊗ₜ[ℝ] axis k

private theorem tuple_eval (k : ℕ) (x : E) (i : Fin 1) :
    S.tensorEval (Coeff k) x (tuple k i) = algebraMap ℝ (Coeff k) (x 0) + axis k := by
  have h : coordinate.val x = x 0 := by change (x - 0) 0 = x 0; rw [sub_zero]
  simp only [tuple, map_add, Subalgebra.tensorEval_tmul, h, Subalgebra.coe_one, Pi.one_apply,
    one_smul, ← Algebra.algebraMap_eq_smul_one]

example (x : E) : familyBody (aug 2) (tuple 2) x = x := by
  apply WithLp.ofLp_injective 2
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]
  change familyBody (aug 2) (tuple 2) x 0 = x 0
  rw [familyBody_apply, tuple_eval, map_add, AlgHom.commutes, aug_axis, add_zero]
  rfl

private abbrev family (k : ℕ) : S →ₐ[ℝ] S ⊗[ℝ] Coeff k :=
  evaluateFamily (powerBasis k).basis (aug k) k (aug_nilpotent k) (tuple k)

private theorem square_eval (k : ℕ) (x : E) :
    S.tensorEval (Coeff k) x (family k (coordinate ^ 2)) =
      (algebraMap ℝ (Coeff k) (x 0)) ^ 2 +
        2 * algebraMap ℝ (Coeff k) (x 0) * axis k + axis k ^ 2 := by
  rw [map_pow, evaluateFamily_coordinate, map_pow, tuple_eval]
  ring

example (x : E) : S.tensorEval (Coeff 2) x (family 2 (coordinate ^ 2)) =
    (algebraMap ℝ (Coeff 2) (x 0)) ^ 2 + 2 * algebraMap ℝ (Coeff 2) (x 0) * axis 2 + axis 2 ^ 2 :=
  square_eval 2 x

example : S.tensorEval (Coeff 2) (0 : E) (family 2 (coordinate ^ 2)) = axis 2 ^ 2 ∧
    S.tensorEval (Coeff 2) (0 : E) (family 2 (coordinate ^ 2)) ≠ 0 := by
  have h : S.tensorEval (Coeff 2) (0 : E) (family 2 (coordinate ^ 2)) = axis 2 ^ 2 := by
    rw [square_eval]
    simp
  exact ⟨h, h.symm ▸ axis_squared_ne_zero⟩

private def offsets : Fin 1 → Fin (powerBasis 2).dim → S :=
  fun _ ↦ ((powerBasis 2).basis.baseChange S).equivFun ((1 : S) ⊗ₜ[ℝ] axis 2)

private theorem offsets_aug (i : Fin 1) :
    familyAugmentation (aug 2) 1 ((((powerBasis 2).basis.baseChange S).equivFun).symm (offsets i)) =
      0 := by
  rw [offsets, LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  funext x
  rw [familyAugmentation_apply, Subalgebra.tensorEval_tmul]
  simp

private theorem tuple_from_body :
    coordinatesWithBody (powerBasis 2).basis id contDiff_id offsets = tuple 2 := by
  have h : smoothPullback (b := 1) id contDiff_id coordinate = coordinate := by
    apply Subtype.ext
    funext x
    exact smoothPullback_apply _ _ _ x
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi, coordinatesWithBody_apply, h, offsets, LinearEquiv.symm_apply_apply, tuple]

-- The finite Taylor polynomial at the moving body is evaluated on the literal offset.
example (x : E) : S.tensorEval (Coeff 2) x (family 2 (coordinate ^ 2)) =
    MvPolynomial.aeval (fun _ : Fin 1 ↦ axis 2) (polynomial 2 (coordinate ^ 2 : S).val x) := by
  have h := tensorEval_evaluateFamily_withBody (powerBasis 2).basis (aug 2) 2 (aug_nilpotent 2)
    id contDiff_id offsets offsets_aug (coordinate ^ 2) x
  rw [tuple_from_body] at h
  simpa only [offsets, LinearEquiv.symm_apply_apply, Subalgebra.tensorEval_tmul,
    Subalgebra.coe_one, Pi.one_apply, one_smul, id_eq] using h

private def lower : Coeff 2 →ₐ[ℝ] Coeff 1 :=
  Ideal.Quotient.factorₐ ℝ (by
    change Ideal.span {X ^ (2 + 1)} ≤ Ideal.span {X ^ (1 + 1)}
    rw [span_pow, span_pow]
    exact Ideal.pow_le_pow_right (by norm_num))

@[simp] private theorem lower_axis : lower (axis 2) = axis 1 := rfl

private theorem axis_one_squared : axis 1 ^ 2 = 0 := by
  change (AdjoinRoot.mk (X ^ (1 + 1)) X) ^ 2 = 0
  rw [← map_pow, AdjoinRoot.mk_eq_zero]

private def shift (x : E) : E := x + EuclideanSpace.single 0 1
private theorem shift_smooth : ContDiff ℝ ∞ shift := contDiff_id.add contDiff_const

-- A nonidentity change of real base and the noninjective coefficient quotient act together.
example :
    (Algebra.TensorProduct.map (smoothPullback shift shift_smooth) lower).comp (family 2) =
      evaluateFamily (powerBasis 1).basis (aug 1) 1 (aug_nilpotent 1)
        (fun i ↦ Algebra.TensorProduct.map (smoothPullback shift shift_smooth) lower (tuple 2 i)) :=
  map_evaluateFamily (powerBasis 2).basis (aug 2) 2 (aug_nilpotent 2) (tuple 2) (powerBasis 1).basis
    (aug 1) 1 (aug_nilpotent 1) shift shift_smooth lower

example : S.tensorEval (Coeff 1) (0 : E)
    (Algebra.TensorProduct.map (smoothPullback shift shift_smooth) lower
      (family 2 (coordinate ^ 2))) = 1 + 2 * axis 1 := by
  have h := AlgHom.congr_fun (tensorEval_comp_map_smoothPullback shift shift_smooth lower (0 : E))
    (family 2 (coordinate ^ 2))
  simp only [AlgHom.comp_apply] at h
  rw [h, square_eval]
  have hshift : shift (0 : E) 0 = 1 := by simp [shift]
  have htwo : lower 2 = 2 := map_natCast lower 2
  simp [hshift, axis_one_squared, htwo, mul_comm]

-- Both inverse laws of the classification concern the literal smooth coordinate values.
example (φ : S →ₐ[ℝ] S ⊗[ℝ] Coeff 2) :
    (familyCoordinateEquiv (b := 1) (n := 1) (powerBasis 2).basis (aug 2) 2
      (aug_nilpotent 2)).symm (fun i ↦ φ (increment (0 : E) i)) = φ := by
  have h := (familyCoordinateEquiv (powerBasis 2).basis (aug 2) 2
    (aug_nilpotent 2)).symm_apply_apply φ
  simpa only [show familyCoordinateEquiv (powerBasis 2).basis (aug 2) 2 (aug_nilpotent 2) φ =
    (fun i ↦ φ (increment (0 : E) i)) from funext (familyCoordinateEquiv_apply _ _ _ _ φ)] using h

example :
    (familyCoordinateEquiv (b := 1) (n := 1) (powerBasis 2).basis (aug 2) 2
      (aug_nilpotent 2)) (family 2) = tuple 2 := by
  simpa only [familyCoordinateEquiv_symm_apply] using
    (familyCoordinateEquiv (powerBasis 2).basis (aug 2) 2
      (aug_nilpotent 2)).apply_symm_apply (tuple 2)

end CartesianFamilyTaylorTest
