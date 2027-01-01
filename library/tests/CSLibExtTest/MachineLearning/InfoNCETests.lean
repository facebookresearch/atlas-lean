/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.InfoNCE
import Mathlib.Tactic.NormNum

/-!
# Tests for the InfoNCE bound

$X = Y$ a fair bit and $K = 2$ draws:

* the mutual information is $\log 2$;
* every critic has an InfoNCE objective at most $\frac{1}{2} \log 2$, half the mutual information,
  since the term vanishes when the other draw equals the paired one;
* the critic $\log 3$ on equal bits and $0$ otherwise has the objective $\frac{1}{2} \log (3/2)$.

Every hypothesis of the theorems is proved for these examples.
-/

namespace CSLibExtTest.MachineLearning.InfoNCE

open Finset Real InformationTheory Cslib.MachineLearning.InfoNCE

-- The fair bit observed twice.
private noncomputable def p : PMF (Bool × Bool) :=
  PMF.ofFintype (fun c => if c.1 = c.2 then 2⁻¹ else 0) (by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    simp
    exact ENNReal.inv_two_add_inv_two)

-- The masses of the fair bit observed twice.
private lemma p_toReal (x y : Bool) : (p (x, y)).toReal = if x = y then 1 / 2 else 0 := by
  simp only [p, PMF.ofFintype_apply]
  split_ifs <;> simp

-- The objective with two draws, written out.
private lemma infoNCE_one (f : Bool → Bool → ℝ) :
    infoNCE 1 p f = ∑ x, ∑ z, 1 / 4 * (if x = z then 0 else 1) *
      log (exp (f x x) / ((exp (f x x) + exp (f x z)) / 2)) := by
  rw [infoNCE]
  refine sum_congr rfl fun x _ => ?_
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  simp only [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
    Fin.prod_univ_one, Equiv.funUnique_symm_apply, p_toReal, Fintype.sum_bool, Fin.sum_univ_succ,
    Fin.sum_univ_zero, uniqueElim_const]
  cases x <;> norm_num

-- With two draws, a log-ratio term is at most `log 2`.
private lemma log_ratio_le (a b : ℝ) : log (exp a / ((exp a + exp b) / 2)) ≤ log 2 := by
  apply log_le_log (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [exp_pos b]

/-- The mutual information of the fair bit observed twice is $\log 2$. -/
example : mutualInfo p = log 2 := by
  rw [mutualInfo_eq_sum]
  simp only [p_toReal, Fintype.sum_bool]
  norm_num
  ring

/-- Every critic has an InfoNCE objective at most $\frac{1}{2} \log 2$ with two draws, below the
mutual information $\log 2$, which the general bounds give. -/
example (f : Bool → Bool → ℝ) :
    infoNCE 1 p f ≤ 1 / 2 * log 2 ∧ 1 / 2 * log 2 < mutualInfo p ∧
      infoNCE 1 p f ≤ mutualInfo p ∧ infoNCE 1 p f ≤ log 2 := by
  have hI : mutualInfo p = log 2 := by
    rw [mutualInfo_eq_sum]
    simp only [p_toReal, Fintype.sum_bool]
    norm_num
    ring
  have hlog : 0 < log 2 := log_pos one_lt_two
  refine ⟨?_, by rw [hI]; linarith, infoNCE_le_mutualInfo 1 p f, ?_⟩
  · rw [infoNCE_one]
    simp only [Fintype.sum_bool]
    norm_num
    linarith [log_ratio_le (f true true) (f true false),
      log_ratio_le (f false false) (f false true)]
  · have := infoNCE_le_log 1 p f
    norm_num at this
    exact this

/-- The critic $\log 3$ on equal bits and $0$ otherwise has the objective
$\frac{1}{2} \log (3/2)$. -/
example : infoNCE 1 p (fun x y => if x = y then log 3 else 0) = 1 / 2 * log (3 / 2) := by
  rw [infoNCE_one]
  simp only [Fintype.sum_bool]
  norm_num [exp_log]
  ring

end CSLibExtTest.MachineLearning.InfoNCE
