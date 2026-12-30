/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.MatrixDiscrepancy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Combinatorics.SmoothedKomlos

/-!
# Numerical square-root logarithmic bound for the Komlós problem

This file proves the numerical part of Theorem `komlos` of N. Bansal, D. Dadush and S. Garg,
*An algorithm for Komlós conjecture matching Banaszczyk's bound* (arXiv:1605.02882): the Komlós
constant in dimension `n` is `O(√(log n))`. The polynomial-time algorithm is not formalized.

`KomlosDiscrepancyWanted.bdg2019NumericalSqrtLogUpperBound_holds` takes the subgaussian signing
weights of `MatrixDiscrepancy.exists_subgaussian_coloring_weights`, which come from the
Gram–Schmidt walk of Bansal, Dadush, Garg and Lovett. Under these weights the average of
`∑ i, exp (√(log n) * |(A x) i|)` is at most `2 n ^ 2`. So some signing has every row of absolute
value at most `3 √(log n)`.
-/

@[expose] public section

open scoped BigOperators ENNReal InnerProductSpace
open MatrixDiscrepancy

namespace KomlosDiscrepancyWanted

/-- **Statement of the Bansal–Dadush–Garg Komlós bound.** The proposition that there are a real
constant $c > 0$ and a natural number $N \ge 3$ such that for every natural number $n \ge N$, the
Komlós constant in dimension $n$ is at most $c \sqrt{\log n}$, where $\log$ is the natural
logarithm.

Only this numerical bound is stated, not the polynomial-time algorithm of the source.

Source: Bansal, Dadush, and Garg, arXiv1605.02882, retained introduction lines
52-60, Theorem `komlos`; efficient randomized/high-probability computation is
an explicit separate gap. -/
def bdg2019NumericalSqrtLogUpperBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    dimensionConstant n ≤ ENNReal.ofReal (c * Real.sqrt (Real.log n))

section Helpers

private theorem discrepancy_le_sqrt_log {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ColumnAdmissible A) :
    discrepancy A ≤ ENNReal.ofReal (3 * Real.sqrt (Real.log n)) := by
  classical
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) < n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  let s := Real.sqrt (Real.log n)
  have hs : 0 < s := Real.sqrt_pos.2 (Real.log_pos hn1)
  have hs_sq : s ^ 2 = Real.log n := Real.sq_sqrt (Real.log_pos hn1).le
  let v (j : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => A i j)
  obtain ⟨w, hw, hw_sum, hmgf⟩ :=
    exists_subgaussian_coloring_weights v ((columnAdmissible_iff_euclidean A).1 hA)
  let signs (x : Fin n → Bool) (j : Fin n) : Fin 2 := if x j then 1 else 0
  have hsign (x : Fin n → Bool) (j : Fin n) :
      signValue (signs x j) = if x j then (1 : ℝ) else -1 := by
    cases h : x j <;> simp [signs, signValue, h]
  let y (x : Fin n → Bool) := A.mulVec (fun j => signValue (signs x j))
  have hrow (i : Fin n) (r : ℝ) :
      ∑ x, w x * Real.exp (r * y x i) ≤ Real.exp (r ^ 2) := by
    have hinner (x : Fin n → Bool) :
        ⟪EuclideanSpace.single i r, ∑ j, signValue (signs x j) • v j⟫_ℝ = r * y x i := by
      rw [EuclideanSpace.inner_single_left, conj_trivial, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, v, y,
        Matrix.mulVec, dotProduct, mul_comm (signValue _)]
    simpa only [← hsign, hinner, PiLp.norm_single, Real.norm_eq_abs, sq_abs] using
      hmgf (EuclideanSpace.single i r)
  let cost (x : Fin n → Bool) := ∑ i, Real.exp (s * |y x i|)
  have hcost (x : Fin n → Bool) : 0 ≤ cost x :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have havg : ∑ x, w x * cost x ≤ 2 * (n : ℝ) * n := by
    simp only [cost, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ i, ∑ x, w x * (Real.exp (s * y x i) + Real.exp ((-s) * y x i)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
        apply mul_le_mul_of_nonneg_left _ (hw x)
        rcases le_or_gt 0 (y x i) with h | h
        · rw [abs_of_nonneg h]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [abs_of_neg h, mul_neg, ← neg_mul]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
      _ ≤ ∑ _i : Fin n, (Real.exp (s ^ 2) + Real.exp ((-s) ^ 2)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa only [mul_add, Finset.sum_add_distrib] using add_le_add (hrow i s) (hrow i (-s))
      _ = 2 * (n : ℝ) * n := by
        simp only [neg_sq, hs_sq, Real.exp_log hn0, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
  obtain ⟨x, hx⟩ := exists_eq_ciInf_of_finite (f := cost)
  have hx_le (z : Fin n → Bool) : cost x ≤ cost z := by
    rw [hx]
    exact ciInf_le ⟨0, by simpa only [mem_lowerBounds, Set.forall_mem_range] using hcost⟩ z
  have hbest : cost x ≤ 2 * (n : ℝ) * n := by
    calc
      cost x = ∑ z, w z * cost x := by rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ z, w z * cost z :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hx_le z) (hw z)
      _ ≤ _ := havg
  have hexp : Real.exp (s * (3 * s)) = (n : ℝ) ^ 3 := by
    have h : s * (3 * s) = Real.log n + Real.log n + Real.log n := by nlinarith
    rw [h, Real.exp_add, Real.exp_add, Real.exp_log hn0]
    ring
  refine (discrepancy_le_signing A (signs x)).trans (ENNReal.ofReal_le_ofReal ?_)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ hs
  apply Real.exp_le_exp.1
  calc
    Real.exp (s * |y x i|) ≤ cost x :=
      Finset.single_le_sum (f := fun j => Real.exp (s * |y x j|))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    _ ≤ 2 * (n : ℝ) * n := hbest
    _ ≤ Real.exp (s * (3 * s)) := by
      rw [hexp, pow_succ, pow_two]
      gcongr
      linarith

end Helpers

/-- **Bansal–Dadush–Garg bound for the Komlós problem, numerical form.** There are a real
constant $c > 0$ and a natural number $N \ge 3$ such that for every natural number $n \ge N$, the
Komlós constant in dimension $n$ is at most $c \sqrt{\log n}$, where $\log$ is the natural
logarithm.

Source: BDG2019, arXiv1605.02882, retained Theorem `komlos`. -/
public theorem bdg2019NumericalSqrtLogUpperBound_holds : bdg2019NumericalSqrtLogUpperBound
    := by
  refine ⟨3, by norm_num, 3, le_rfl, fun n hn => (dimensionConstant_le_iff n _).2 ?_⟩
  exact fun A hA => discrepancy_le_sqrt_log hn A hA

end KomlosDiscrepancyWanted
