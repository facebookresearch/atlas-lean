/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.CSP.PayoffDictatorshipTest
import CSLibExt.Complexity.CSP.DictatorshipTest
import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import MathlibExt.Probability.ProbabilityMassFunction.ExpectationBind
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Cslib.Complexity.CSP Cslib.Complexity.CSP.PayoffDictatorshipTest

namespace CSLibExtTest.PayoffDictatorshipTest

-- The one-predicate test with independently sampled columns gives the same score at fixed length.
example {q k R : ℕ} [hq : NeZero q] (T : DictatorshipTest (Fin q) k)
    (P : Set (Fin k → Fin q)) (F : (Fin R → Fin q) → PMF (Fin q)) :
    let U : PayoffDictatorshipTest R (predicatePayoff P) :=
      ⟨T.weight.bind fun j ↦ ((T.column j).iidTuple R).map fun t ↦ ((), fun p r ↦ t r p)⟩
    (U.score F : ℝ) = T.acceptance P F := by
  classical
  intro U
  rw [score_eq_sum, ← PMF.expect_eq_sum]
  simp only [U, PMF.expect_bind, PMF.expect_map]
  simp only [PMF.expect_eq_sum, Function.comp_apply, DictatorshipTest.acceptance,
    Finset.sum_filter, predicatePayoff, apply_ite Subtype.val,
    Set.Icc.coe_one, Set.Icc.coe_zero, mul_ite, mul_one, mul_zero]

-- Check the uniform-product normalization against the Boolean cube prerequisite.
example {R : ℕ} (F : (Fin R → Bool) → PMF Bool) (d : ℕ) (j : Fin R) :
    degreeInfluence F d j =
      ∑ a, BooleanCube.boolInfluence (degreePart d fun z ↦ (F z a).toReal) j := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [PMF.influence, PMF.iidTuple_uniformFintype, BooleanCube.boolInfluence,
    Fintype.expect_eq_sum_div_card, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Fintype.sum_bool, BooleanCube.flipCoord]
  simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  norm_num only [Fintype.card_bool]
  cases h : z j <;> rw [← h, Function.update_eq_self, h] <;>
    simp only [Bool.not_false, Bool.not_true] <;> ring

-- A repeated query receives independent answers. No deterministic assignment scores here.
private noncomputable def repeated : PayoffDictatorshipTest 1
    (predicatePayoff {a : Fin 2 → Fin 2 | a 0 ≠ a 1}) :=
  ⟨PMF.pure ((), fun _ _ ↦ 0)⟩

example : repeated.completeness = 0 := by
  apply Subtype.ext
  have h := (repeated.completeness_spec.2 Nat.zero_lt_one).1
  obtain ⟨j, hj⟩ := h
  rw [← hj]
  simp [PayoffInstance.value_eq_sum, repeated, PMF.pure_apply, apply_ite ENNReal.toReal,
    ite_mul, predicatePayoff]

private theorem uniform_score :
    (repeated.score (fun _ ↦ PMF.uniformFintype (Fin 2)) : ℝ) = 1 / 2 := by
  rw [score_eq_sum]
  simp only [repeated, PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
    ENNReal.toReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two, predicatePayoff, PMF.uniformFintype_apply, Fin.prod_univ_two,
    finTwoArrowEquiv_symm_apply]

-- A constant randomized table meets even the threshold zero, at every cutoff.
example (d : ℕ) : 1 / 2 ≤ (repeated.soundness 0 d : ℝ) := by
  rw [← uniform_score]
  exact (repeated.soundness_le_iff 0 d _).mp le_rfl (fun _ ↦ PMF.uniformFintype (Fin 2))
    (fun j ↦ (degreeInfluence_const _ d j).le)

-- At degree zero only constants survive, even for a nonconstant table entry.
example {A : Type*} [instA : Fintype A] {R : ℕ} (f : (Fin R → A) → ℝ) (x y : Fin R → A) :
    degreePart 0 f x = degreePart 0 f y := by
  unfold degreePart
  dsimp only
  refine Submodule.span_induction
    (p := fun v : EuclideanSpace ℝ (Fin R → A) ↦ fun _ ↦ v x = v y)
    ?_ rfl ?_ ?_ (Submodule.starProjection_apply_mem _ _)
  · rintro v ⟨S, hS, hv⟩
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS), Finset.coe_empty] at hv
    exact hv.empty x y
  · exact fun _ _ _ _ hu hv ↦ congrArg₂ (· + ·) hu hv
  · exact fun a _ _ hv ↦ congrArg (a • ·) hv

-- Both output indicators contribute: the bit dictator has influence 1/4 + 1/4 at degree one.
example : degreeInfluence (fun z : Fin 1 → Bool ↦ PMF.pure (z 0)) 1 0 = 1 / 2 := by
  have h (f : (Fin 1 → Bool) → ℝ) : degreePart 1 f = f :=
    degreePart_of_dependsOn (S := Finset.univ) (by simp) (by
      rw [Finset.coe_univ]
      exact dependsOn_univ f)
  simp only [degreeInfluence, h, PMF.influence, PMF.iidTuple_uniformFintype,
    ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, Function.update_self]
  norm_num [PMF.pure_apply]

end CSLibExtTest.PayoffDictatorshipTest
