/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AssociationTests.SpectralAnnotation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum

/-! # Tests of blockwise identification for annotation scores -/

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Probability.Finance.PortfolioVariance (covMatrix)
open Domains.Biology.StatisticalGenetics.SpectralAnnotation

namespace SpectralAnnotationTest

-- The two scores in a block have opposite loadings. Ignore the entries inside a block.
example :
    let u := fun i : Fin 3 × Bool ↦ if i.2 then (1 : ℝ) else -1
    let Q := Matrix.of fun i j ↦ if i.1 = j.1 then 0 else u i * u j
    (∃! t, logSystem Prod.fst Q t) ∧
    ∀ t, logSystem Prod.fst Q t → ∀ h : Fin 3 × Bool, h.1 ≠ 0 →
      (-1 : ℝ) = Q (0, true) h * Q (0, false) h / Real.exp (2 * t h) := by
  intro u Q
  have onto : Function.Surjective (Prod.fst : Fin 3 × Bool → Fin 3) :=
    fun i ↦ ⟨(i, true), rfl⟩
  have cross (i j : Fin 3 × Bool) (h : i.1 ≠ j.1) : Q i j = 1 * (u i * u j) := by
    simp [Q, h]
  have ne (i j : Fin 3 × Bool) (h : i.1 ≠ j.1) : Q i j ≠ 0 := by
    have nz (k : Fin 3 × Bool) : u k ≠ 0 := by unfold u; split <;> norm_num
    rw [cross i j h, one_mul]
    exact mul_ne_zero (nz i) (nz j)
  obtain ⟨_, uniq, signed⟩ := identify onto (by simp) zero_lt_one cross ne
  refine ⟨uniq, fun t ht h hh ↦ ?_⟩
  simpa [u] using (signed t ht (0, true) (0, false)).2.2 h hh.symm hh.symm

-- Two blocks admit a second solution even with no zero cross-block entries.
example : ∃ u ≠ (0 : Bool → ℝ), logSystem id (Matrix.of fun _ _ ↦ 1) u := by
  have ht : logSystem id (Matrix.of fun _ _ ↦ 1) (0 : Bool → ℝ) := by
    intro i j _
    simp
  exact ⟨_, ht.two_blocks one_ne_zero⟩

-- Three copies of a centered sign are independent given the sign, not unconditionally.
example :
    let P := bernoulliMeasure true false (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)
    let Z := fun (_ : Fin 3) (x : Bool) ↦ if x then (1 : ℝ) else -1
    ∃! t, logSystem id (covMatrix P Z) t := by
  intro P Z
  let C : Set Bool := {true}
  have hC : MeasurableSet C := measurableSet_singleton _
  have hp : P.real C ∈ Set.Ioo (0 : ℝ) 1 := by
    unfold P
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ hC (by decide) (by decide)]
    norm_num
  have hZ (i) : MemLp (Z i) 2 P := .of_discrete
  have mean (i) : (∫ x, Z i x ∂P) = 0 := by
    unfold P
    rw [integral_bernoulliMeasure]
    norm_num [Z]
  have hv (i) : Var[Z i; P] = 1 := by
    rw [variance_eq_sub (hZ i), mean i]
    unfold P
    rw [integral_bernoulliMeasure]
    norm_num [Z]
  have ind (i j) (S : Set Bool) (x : Bool) (e : S = {x}) (pos : 0 < P.real S) :
      IndepFun (Z i) (Z j) P[|S] := by
    have := cond_isProbabilityMeasure (ENNReal.toReal_ne_zero.mp pos.ne').1
    refine (indepFun_const_left (Z i x) (Z j)).congr ?_ Filter.EventuallyEq.rfl
    apply ae_cond_of_forall_mem (e ▸ measurableSet_singleton _)
    intro y hy
    rw [e, Set.mem_singleton_iff] at hy
    rw [hy]
  have hind (i j : Fin 3) (_ : id i ≠ id j) :
      IndepFun (Z i) (Z j) P[|C] ∧ IndepFun (Z i) (Z j) P[|Cᶜ] := by
    refine ⟨ind i j C true rfl hp.1, ind i j Cᶜ false ?_ ?_⟩
    · ext x; cases x <;> simp [C]
    · rw [probReal_compl_eq_one_sub hC]; exact sub_pos.mpr hp.2
  have nz (i j : Fin 3) (_ : id i ≠ id j) : covMatrix P Z i j ≠ 0 := by
    change cov[Z i, Z i; P] ≠ 0
    rw [covariance_self (hZ i).aemeasurable, hv i]
    exact one_ne_zero
  exact (blockwise (b := id) Function.surjective_id (by simp) hC hp hZ mean hv hind nz).2.1

end SpectralAnnotationTest
