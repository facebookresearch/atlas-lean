/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.ContDiffTaylorAlgebra.Evaluation
import Mathlib.Tactic.NormNum

/-! # Clients for Taylor evaluation in a nilpotent augmented real algebra -/

open ContDiffTaylor MvPolynomial

noncomputable section

namespace ContDiffTaylorEvaluationTest

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "I" => idealOfVars (Fin 1) ℝ

private def evZero : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] ℝ := aeval (fun _ : Fin 1 ↦ (0 : ℝ))

private theorem ker_evZero : RingHom.ker evZero.toRingHom = I := by
  classical
  have h : I = RingHom.ker (RingHomClass.toRingHom
      (aeval (R := ℝ) (fun _ : Fin 1 ↦ (0 : MvPolynomial (Fin 1) ℝ)))) := by
    simpa only [idealOfVars, Set.image_univ, Set.compl_univ, Set.mem_empty_iff_false, ite_false] using
      (span_X_image_eq_ker_aeval_ite_mem (R := ℝ) (Set.univ : Set (Fin 1)))
  have hc : (Algebra.ofId ℝ (MvPolynomial (Fin 1) ℝ)).comp evZero =
      aeval (fun _ : Fin 1 ↦ (0 : MvPolynomial (Fin 1) ℝ)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [evZero]
  ext p
  rw [h, ← hc, RingHom.mem_ker, RingHom.mem_ker]
  change evZero p = 0 ↔ C (evZero p) = (0 : MvPolynomial (Fin 1) ℝ)
  exact (map_eq_zero_iff C (C_injective (Fin 1) ℝ)).symm

private theorem evZero_kills_pow (k : ℕ) (p : MvPolynomial (Fin 1) ℝ)
    (hp : p ∈ I ^ (k + 1)) : evZero p = 0 := by
  have h : I ^ (k + 1) ≤ RingHom.ker evZero.toRingHom := by
    rw [ker_evZero]
    calc
      I ^ (k + 1) ≤ I ^ 1 := Ideal.pow_le_pow_right (show 1 ≤ k + 1 by omega)
      _ = I := pow_one _
  exact h hp

private def augmentation (k : ℕ) : TaylorQuotient 1 k →ₐ[ℝ] ℝ :=
  Ideal.Quotient.liftₐ _ evZero (evZero_kills_pow k)

private theorem augmentation_nilpotent (k : ℕ) :
    RingHom.ker (augmentation k).toRingHom ^ (k + 1) = ⊥ := by
  have hle : I ^ (k + 1) ≤ RingHom.ker evZero.toRingHom :=
    fun p hp ↦ evZero_kills_pow k p hp
  have hker := Ideal.ker_quotient_lift evZero.toRingHom hle
  rw [ker_evZero] at hker
  have h : RingHom.ker (augmentation k).toRingHom =
      Ideal.map (Ideal.Quotient.mk (I ^ (k + 1))) I := hker
  rw [h, ← Ideal.map_pow]
  exact Ideal.map_quotient_self _

private abbrev epsilon (k : ℕ) : TaylorQuotient 1 k :=
  Ideal.Quotient.mk (I ^ (k + 1)) (X 0)

private theorem epsilon_squared_ne_zero : epsilon 2 ^ 2 ≠ 0 := by
  change (Ideal.Quotient.mk (I ^ 3) (X 0)) ^ 2 ≠ 0
  rw [← map_pow]
  intro hz
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp hz
  rw [X_pow_eq_monomial, monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero] at hm
  norm_num [Finsupp.degree_single] at hm

private abbrev generator : smoothFunctions E₁ := increment (0 : E₁) 0

private abbrev squareEvaluation : smoothFunctions E₁ →ₐ[ℝ] TaylorQuotient 1 2 :=
  (coordinateEquiv (augmentation 2) 2 (augmentation_nilpotent 2)).symm
    (fun _ : Fin 1 ↦ epsilon 2)

/-- Realized evaluation into the order-two coefficient algebra preserves the nonzero square
of its nilpotent coordinate. -/
example : squareEvaluation (generator ^ 2) = epsilon 2 ^ 2 ∧
    squareEvaluation (generator ^ 2) ≠ 0 := by
  have h : squareEvaluation (generator ^ 2) = epsilon 2 ^ 2 := by
    rw [squareEvaluation, coordinateEquiv_symm_apply, map_pow, evaluateAugmented_coordinate]
  exact ⟨h, h.symm ▸ epsilon_squared_ne_zero⟩

private abbrev lower : TaylorQuotient 1 2 →ₐ[ℝ] TaylorQuotient 1 1 :=
  Ideal.Quotient.factorₐ ℝ (Ideal.pow_le_pow_right (by decide))

/-- Mapping coefficients down to order one is compatible with Taylor evaluation, and kills the
square that was nonzero at order two. -/
example : lower (squareEvaluation (generator ^ 2)) = 0 := by
  rw [squareEvaluation, coordinateEquiv_symm_apply]
  have h := AlgHom.congr_fun (comp_evaluateAugmented (augmentation 2) (augmentation 1)
    (fun _ : Fin 1 ↦ epsilon 2) (augmentation_nilpotent 2) (augmentation_nilpotent 1) lower)
    (generator ^ 2)
  change (lower.comp (evaluateAugmented (augmentation 2) 2
    (fun _ : Fin 1 ↦ epsilon 2) (augmentation_nilpotent 2))) _ = 0
  rw [h, map_pow, evaluateAugmented_coordinate]
  have he : lower (epsilon 2) = epsilon 1 := rfl
  rw [he, epsilon, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow Ideal.mem_span_range_self 2)

/-- Choosing a larger valid bound for the same algebra does not alter its realized map. -/
example (coords : Fin 1 → TaylorQuotient 1 2) :
    evaluateAugmented (augmentation 2) 2 coords (augmentation_nilpotent 2) =
      evaluateAugmented (augmentation 2) 3 coords (le_bot_iff.mp (by
        rw [← augmentation_nilpotent 2]
        exact Ideal.pow_le_pow_right (by decide))) :=
  evaluateAugmented_eq_of_orders (augmentation 2) coords _ _

private theorem real_augmentation_order_zero :
    RingHom.ker (AlgHom.id ℝ ℝ).toRingHom ^ (0 + 1) = ⊥ := by
  rw [zero_add, pow_one]
  exact (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id

/-- At order zero the evaluator gives the ordinary value of the square function at the
nonzero real body, not the value at the origin. -/
example : evaluateAugmented (AlgHom.id ℝ ℝ) 0 (fun _ : Fin 1 ↦ (3 : ℝ))
    real_augmentation_order_zero (generator ^ 2) = 9 := by
  rw [evaluateAugmented_apply, aeval_eq_eval]
  let increments : E₁ := WithLp.toLp 2
    (fun _ : Fin 1 ↦ (3 : ℝ) - algebraMap ℝ ℝ 3)
  let body : E₁ := WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 : ℝ))
  change eval (fun i ↦ increments i) (polynomial 0 (generator ^ 2 : smoothFunctions E₁) body) = 9
  rw [eval_polynomial]
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_mul, iteratedFDeriv_zero_apply]
  change (body - 0) 0 ^ 2 = 9
  rw [sub_zero]
  change (3 : ℝ) ^ 2 = 9
  norm_num

end ContDiffTaylorEvaluationTest
