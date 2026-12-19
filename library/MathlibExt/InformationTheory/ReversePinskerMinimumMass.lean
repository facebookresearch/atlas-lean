/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **Reverse Pinsker bound from a lower atom mass.** Let $p,q$ be probability laws on the
same finite alphabet and let $m>0$ satisfy $q_x\ge m$ at every letter. Write $v$ for their total
variation distance, half the sum of $|p_x-q_x|$. The relative entropy in nats satisfies
$D(p\Vert q)\le\log(1+2v^2/m)\le 2v^2/m$, with zero terms omitted from the logarithmic sum.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.6, reverse Pinsker comparison before (7.33), p. 132, stated for the
smallest reference mass. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem reverse_pinsker_minimum_mass {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1) {m : ℝ}
    (hm : 0 < m) (hq : ∀ x, m ≤ q x) :
    let v := (∑ x, |p x - q x|) / 2
    let K := ∑ x, p x * log (p x / q x)
    K ≤ log (1 + 2*v^2/m) ∧ log (1 + 2*v^2/m) ≤ 2*v^2/m := by
  classical
  intro v K
  let d := fun x => p x-q x
  have dsum : ∑ x, d x = 0 := by simp [d,sum_sub_distrib,pn,qn]
  have small (i : X) : |d i| ≤ v := by
    have h : |∑ j ∈ univ.erase i, d j| ≤ ∑ j ∈ univ.erase i, |d j| := abs_sum_le_sum_abs ..
    have e := sum_erase_add (f := d) univ (mem_univ i)
    have e' := sum_erase_add (f := fun j => |d j|) univ (mem_univ i)
    rw [dsum] at e; rw [show ∑ j ∈ univ.erase i, d j = -d i by linarith, abs_neg] at h
    change |d i| ≤ (∑ j, |d j|)/2; linarith
  let B := ∑ x, p x*(p x/q x)
  have bp : 0 < B := by
    have ex : ∃ x, 0 < p x := by
      by_contra! h
      have hh := sum_nonpos (s := univ) (fun x _ => h x); linarith
    obtain ⟨x,hx⟩ := ex
    exact sum_pos' (fun j _ => mul_nonneg (hp _) (div_nonneg (hp _) ((hm.trans_le (hq _)).le)))
      ⟨x,mem_univ _,mul_pos hx (div_pos hx (hm.trans_le (hq _)))⟩
  have chi : B-1 = ∑ x, (d x)^2/q x := by
    have term (x) : p x*(p x/q x) - (2*p x-q x) = (d x)^2/q x := by
      dsimp [d]; field_simp [(hm.trans_le (hq x)).ne']; ring
    simp_rw [← term]; norm_num [B,sum_sub_distrib,← mul_sum,pn,qn]
  have bd : B ≤ 1+2*v^2/m := by
    have hh (x) : (d x)^2 / q x ≤ v*|d x|/m := by
      calc _ ≤ (d x)^2/m := div_le_div_of_nonneg_left (sq_nonneg _) hm (hq x)
           _ ≤ _ := by rw [← sq_abs, sq]; gcongr; exact small x
    have h := sum_le_sum (s := univ) fun x _ => hh x
    rw [← sum_div,← mul_sum,← chi,show (∑ i, |d i|) = 2*v by dsimp [d,v]; ring] at h
    rw [show v*(2*v) = 2*v^2 by ring] at h; linarith
  have tangent (x) : p x*log (p x/q x) ≤ p x*log B + p x*((p x/q x)/B-1) := by
    rcases (hp x).eq_or_lt with h | h
    · simp [← h]
    · have t := log_le_sub_one_of_pos (div_pos (div_pos h (hm.trans_le (hq x))) bp)
      rw [log_div (div_pos h (hm.trans_le (hq x))).ne' bp.ne'] at t
      nlinarith [mul_le_mul_of_nonneg_left t h.le]
  have h := sum_le_sum (s := univ) fun x _ => tangent x
  have e (x) : p x*((p x/q x)/B-1) = (p x*(p x/q x))/B-p x := by ring
  simp_rw [e] at h; rw [sum_add_distrib,← sum_mul,pn,one_mul,sum_sub_distrib,← sum_div,pn] at h
  change K ≤ log B + (B/B-1) at h; rw [div_self bp.ne'] at h
  exact ⟨(by linarith : K ≤ log B).trans (log_le_log bp bd), by
    have ht := log_le_sub_one_of_pos (bp.trans_le bd); linarith⟩

end InformationTheory
