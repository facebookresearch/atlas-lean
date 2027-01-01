/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Filter
open scoped BigOperators Topology

private lemma correction {I : Type*} [Fintype I] (p : I → ℝ) (u d : ℝ)
    (hp : ∀ i, 0 ≤ p i) (small : ∀ i, |u| * p i ≤ d) (bound : d < 1) :
    |log (∏ i, (1 + u * p i)) - u * (∑ i, p i) + u ^ 2 / 2 * (∑ i, p i ^ 2)| ≤
      |u| ^ 2 * (∑ i, p i ^ 2) * (d / (1 - d)) := by
  have abs' i : |-(u*p i)|=|u| *p i := by rw [abs_neg,abs_mul,abs_of_nonneg (hp i)]
  have near i : |-(u*p i)|<1 := (abs' i).le.trans_lt ((small i).trans_lt bound)
  have pos i : 0<1+u*p i := by linarith only [le_abs_self (-(u*p i)),near i]
  have cell i := abs_log_sub_add_sum_range_le (near i) 2
  have each i : |log (1+u*p i)-u*p i+u^2/2*p i^2|≤|u|^2*p i^2*(d/(1-d)) := by
    have h := cell i
    simp only [sum_range_succ,sum_range_zero,zero_add,Nat.cast_zero,Nat.cast_one,
      pow_one,div_one,sub_neg_eq_add,abs' i] at h
    have rhs : (|u| *p i)^3/(1-|u| *p i)≤|u|^2*p i^2*(d/(1-d)) := by
      have z := (div_le_div₀ ((mul_nonneg (abs_nonneg u) (hp i)).trans (small i)) (small i)
        (sub_pos.mpr bound) (sub_le_sub_left (small i) 1))
      calc
        _ = (|u|^2*p i^2)*((|u| *p i)/(1-|u| *p i)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left z (by positivity)
    apply le_trans _ rhs; convert h using 2; push_cast; ring
  rw [log_prod (fun i _ => (pos i).ne'),mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  convert (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => each i)) using 1
  rw [mul_sum,sum_mul]

/-- **Quadratic error of the Poisson generating approximation for rare independent bits.**
For each row of a finite triangular array, sum independent Bernoulli variables of
possibly unequal biases. At argument $1+u$ compare its log generating function with
that of a Poisson variable of the same mean. Write $V$ for the sum of the squared
biases. If every $|u|p_i\le d<1$, the absolute error after the correction $-u^2V/2$
is at most $u^2Vd/(1-d)$. For fixed real $u$, if the numbers $d$ tend to zero and $V>0$
in every row, the uncorrected signed discrepancy divided by $V$ tends to $-u^2/2$.
No boundedness of the row means or common row size is required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, asks about products of bits with heterogeneous
biases. The finite cubic error and limiting quadratic correction to the Poisson generating
function are proved here. -/
theorem rare_bit_poisson_correction (m : ℕ → ℕ) (p : (n : ℕ) → Fin (m n) → ℝ)
    (hp : ∀ n i, p n i ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) (d : ℕ → ℝ)
    (small : ∀ n i, |u| * p n i ≤ d n) (bound : ∀ n, d n < 1)
    (lim : Tendsto d atTop (𝓝 0)) (nonzero : ∀ n, 0 < ∑ i, p n i ^ 2) :
    let V := fun n => ∑ i,p n i^2
    let D := fun n => log (∏ i,(1+u*p n i))-u*(∑ i,p n i)
    (∀ n,|D n+u^2/2*V n|≤|u|^2*V n*(d n/(1-d n))) ∧
      Tendsto (fun n => D n/V n) atTop (𝓝 (-(u^2)/2)) := by
  intro V D
  have est n := correction (p n) u (d n) (fun i => (hp n i).1) (small n) (bound n)
  refine ⟨est,?_⟩
  have hz : Tendsto (fun n => |u|^2*(d n/(1-d n))) atTop (𝓝 0) := by
    have q := lim.div (tendsto_const_nhds.sub lim) (by norm_num : (1:ℝ)-0≠0)
    simpa only [Pi.div_apply,Pi.sub_apply,sub_zero,zero_div,mul_zero] using q.const_mul (|u|^2)
  have h := squeeze_zero (fun n => abs_nonneg (D n/V n+u^2/2)) (fun n => ?_) hz
  · have c : Tendsto (fun n => D n/V n+u^2/2) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr h
    have res := c.sub_const (u^2/2)
    change Tendsto (fun n => (D n/V n+u^2/2)-u^2/2) atTop (𝓝 (0-u^2/2)) at res
    have form : (fun n => (D n/V n+u^2/2)-u^2/2) = (fun n => D n/V n) := by funext n; ring
    rw [form] at res; simpa only [zero_sub,neg_div] using res
  · have vn : V n≠0 := (nonzero n).ne'
    rw [show D n/V n+u^2/2=(D n+u^2/2*V n)/V n by field_simp [vn],
      abs_div,abs_of_pos (nonzero n),div_le_iff₀ (nonzero n)]
    have z : |D n+u^2/2*V n|≤|u|^2*V n*(d n/(1-d n)) := est n
    linarith only [z]

end MathlibExt.Probability
