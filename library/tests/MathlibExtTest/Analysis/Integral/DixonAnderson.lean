/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Integral.DixonAnderson
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Polynomial

namespace DixonAndersonTest
open DixonAnderson Finset Matrix Set MeasureTheory Polynomial
open scoped Interval Polynomial Matrix BigOperators

private def nodes : Fin 3 → ℝ := ![2, 1, 0]

private def params : Fin 3 → ℕ := ![2, 3, 2]

private lemma ordered : StrictAnti nodes := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [nodes]

private lemma lower (i) : 2 ≤ params i := by fin_cases i <;> decide

-- Check the normalization using the closed form, independently of the moment entries below.
example : (∫ x : Fin 2 → ℝ in Set.univ.pi (fun i ↦ Ioo (nodes i.succ) (nodes i.castSucc)),
    (∏ i, ∏ j ∈ Finset.Ioi i, (x i - x j)) * ∏ i, ∏ k, |x i - nodes k| ^ (params k - 1)) =
    1 / 45 := by
  obtain ⟨box, value⟩ := integral_interlacing nodes ordered params lower
  rw [box, value]; norm_num [Fin.prod_univ_succ, Fin.sum_univ_succ, params, nodes,
    show Finset.Iio (0 : Fin 3) = ∅ by decide, show Finset.Iio (1 : Fin 3) = {0} by decide,
    show Finset.Iio (2 : Fin 3) = {0, 1} by decide, Nat.factorial]

private lemma wt {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 2) :
    (∏ k, |t - nodes k| ^ (params k - 1)) = (2 - t) * (t - 1) ^ 2 * t := by
  simp [Fin.prod_univ_succ, nodes, params, abs_of_nonpos (sub_nonpos.mpr hi), abs_of_nonneg lo]
  ring

private noncomputable def primitive (i : Fin 2) : ℝ[X] := ![
  -X ^ 5 * C (1 / 5) + X ^ 4 - X ^ 3 * C (5 / 3) + X ^ 2,
  -X ^ 6 * C (1 / 6) + X ^ 5 * C (4 / 5) - X ^ 4 * C (5 / 4) + X ^ 3 * C (2 / 3)] i

private lemma deriv (i : Fin 2) (x : ℝ) :
    (derivative (primitive i)).eval x = x ^ i.val * ((2 - x) * (x - 1) ^ 2 * x) := by
  fin_cases i <;> norm_num [primitive, derivative_add, derivative_sub, derivative_mul,
    derivative_pow]
    <;> ring

-- Four separate one-dimensional integrations verify the signed determinant, not only its norm.
private lemma entries : intervalMoments nodes params = !![2 / 15, 2 / 15; 13 / 60, 1 / 20] := by
  ext i j
  have lo : ∀ j : Fin 2, 0 ≤ nodes j.succ := by intro k; fin_cases k <;> norm_num [nodes]
  have hi : ∀ j : Fin 2, nodes j.castSucc ≤ 2 := by intro k; fin_cases k <;> norm_num [nodes]
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := nodes j.succ) (b := nodes j.castSucc)
    (fun x _ ↦ (primitive i).hasDerivAt x)
    ((derivative (primitive i)).continuous.intervalIntegrable _ _)
  calc intervalMoments nodes params i j = ∫ t in nodes j.succ..nodes j.castSucc,
        (derivative (primitive i)).eval t := by
          apply intervalIntegral.integral_congr; intro t ht
          rw [uIcc_of_le (ordered Fin.castSucc_lt_succ).le] at ht
          dsimp only; rw [deriv, wt ((lo j).trans ht.1) (ht.2.trans (hi j))]
       _ = _ := by rw [eq]; fin_cases i <;> fin_cases j <;> norm_num [nodes, primitive]

example : (intervalMoments nodes params).det = -(1 / 45 : ℝ) := by
  rw [entries, det_fin_two]; norm_num

-- The one-dimensional beta integral on [1,4] with both parameters two.
example : |(intervalMoments (![4, 1] : Fin 2 → ℝ) (fun _ ↦ 2)).det| = 9 / 2 := by
  have h : StrictAnti (![4, 1] : Fin 2 → ℝ) := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [abs_det_intervalMoments _ h _ (fun _ ↦ le_rfl)]
  norm_num [Fin.prod_univ_succ, Fin.sum_univ_succ, show Finset.Iio (0 : Fin 2) = ∅ by decide,
    show Finset.Iio (1 : Fin 2) = {0} by decide, Nat.factorial]

-- No moving variables: both the factorial ratio and the empty determinant are one.
example (a : Fin 1 → ℝ) : |(intervalMoments a (fun _ ↦ 3)).det| = 1 := by simp

end DixonAndersonTest
