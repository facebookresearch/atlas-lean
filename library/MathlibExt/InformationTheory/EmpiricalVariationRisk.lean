/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.Multinomial
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real ProbabilityTheory

/-- **A finite-sample total-variation risk bound for categorical frequencies.**
Take $n>0$ independent draws from a probability vector $p$ on $k>0$ categories, allowing
zero masses. The expected total variation between the empirical frequencies and $p$ is at
most $\sum_i\sqrt{p_i(1-p_i)}/(2\sqrt n)$, hence at most
$\min\{1,\sqrt{(k-1)/n}/2\}$. Total variation means half the sum of absolute coordinate
errors; the expectation here uses the actual multinomial count law.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.8(b), (VI.15), p. 664, asks for the empirical-law
upper bound up to constants when $k\ge2$. The distribution-dependent finite bound, its
explicit constant and the one-category case are proved here; no minimax lower bound is asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem empirical_variation_risk {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (n : ℕ) (hn : 0 < n) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (pn : ∑ j, p j = 1) :
    let m := multinomialReal n p
    let risk := ∑ x ∈ piAntidiag univ n, m x * ((∑ j, |(x j : ℝ) / n - p j|) / 2)
    risk ≤ (∑ j, √(p j * (1 - p j))) / (2 * √(n : ℝ)) ∧
      risk ≤ min 1 (√(((Fintype.card J : ℝ) - 1) / n) / 2) := by
  intro m risk
  let B := piAntidiag (univ : Finset J) n
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have sp := sqrt_pos.mpr np
  have mn x : 0≤m x := multinomialReal_nonneg hp x
  have norm : ∑ x ∈ B,m x=1 := sum_multinomialReal pn
  have one j := (single_le_sum (s := univ) (fun t _ => hp t) (mem_univ j)).trans_eq pn
  let e := fun (x : J → ℕ) j => |(x j:ℝ)/n-p j|
  have coord j : (∑ x ∈ B,m x*e x j) ≤ √(p j*(1-p j))/√(n:ℝ) := by
    have z := sum_mul_sq_le_sq_mul_sq B (fun x => √(m x)) (fun x => √(m x)*e x j)
    have mass x : √(m x)*(√(m x)*e x j)=m x*e x j := by rw [← mul_assoc,mul_self_sqrt (mn x)]
    have moment := sum_covariance_multinomialReal (N := n) pn hp j j
    have mom : ∑ x ∈ B, m x*(e x j)^2 = p j*(1-p j)/n := by
      have atom x : m x*(e x j)^2 = (((x j:ℝ)-n*p j)*((x j:ℝ)-n*p j)*m x)/n^2 := by
        dsimp [e]; rw [sq_abs]; field_simp [np.ne']
      simp_rw [atom,← sum_div]; dsimp only [B,m]; rw [moment]; simp; field_simp
    simp only [mass,mul_pow,sq_sqrt (mn _),norm,one_mul,mom] at z
    rw [← sqrt_div (mul_nonneg (hp j) (sub_nonneg.mpr (one j)))]; exact le_sqrt_of_sq_le z
  have shape : risk=(∑ j,∑ x ∈ B,m x*e x j)/2 := by
    dsimp only [risk,B,e]; simp_rw [← mul_div_assoc,mul_sum,← sum_div]; rw [sum_comm]
  have first : risk≤(∑ j,√(p j*(1-p j)))/(2*√(n:ℝ)) := by
    rw [shape]; have z := sum_le_sum (s := univ) fun j _ => coord j; rw [← sum_div] at z
    calc _ ≤ ((∑ j,√(p j*(1-p j)))/√(n:ℝ))/2 := by linarith
         _ = _ := by ring
  refine ⟨first,le_min ?_ ?_⟩
  · have pt x (hx : x ∈ B) : (∑ j,e x j)≤2 := by
      have cnt := (mem_piAntidiag.mp hx).1
      have h : (∑ j,(x j:ℝ)/n)=1 := by rw [← sum_div,← Nat.cast_sum,cnt,div_self np.ne']
      have z := sum_le_sum (s := univ) fun j _ => abs_sub ((x j:ℝ)/n) (p j)
      simpa [e,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) np.le),abs_of_nonneg (hp _),
        sum_add_distrib,h,pn,one_add_one_eq_two] using z
    have z := sum_le_sum (s := B) fun x hx =>
      mul_le_of_le_one_right (mn x) (show (∑ j,e x j)/2≤1 by linarith [pt x hx])
    exact z.trans_eq norm
  · have cs := sum_mul_sq_le_sq_mul_sq univ (fun j => √(p j)) (fun j => √(1-p j))
    simp only [← sqrt_mul (hp _),sq_sqrt (hp _),sq_sqrt (sub_nonneg.mpr (one _)),pn,
      one_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at cs
    have ck : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast (Fintype.card_pos (α := J))
    apply first.trans; rw [sqrt_div (sub_nonneg.mpr ck)]
    have z := le_sqrt_of_sq_le cs; have h := div_le_div_of_nonneg_right z sp.le
    convert div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2) using 1; ring

end InformationTheory
