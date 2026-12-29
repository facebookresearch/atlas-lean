/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real

/-- **Counting occupied frequencies controls the loss between Walsh power norms.**
For a nonzero table put $L_t=(\sum_S|\widehat f(S)|^t)^{1/t}$ and let $m$ be the number
of occupied frequencies. For $0<p<q$ one has $L_q\le L_p\le m^{1/p-1/q}L_q$, and
$L_q=L_p$ exactly when $m=1$. With $B$ the largest coefficient magnitude, the endpoint
comparison is $B\le L_p\le m^{1/p}B$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.8, p. 86, asks for monotonicity of the unnormalized spectral
power norms for 0<p≤q≤∞. The finite positive exponents and max-norm endpoint, the reverse
comparison with a support-size factor, and single-frequency equality in the strict-exponent
monotonicity bound are proved here. -/
theorem walsh_power_norm_support_loss {n : ℕ} (f : BoolCube n → ℝ) (hf : f ≠ 0)
    (p q : ℝ) (hp : 0 < p) (hpq : p < q) :
    let c := fun S => |boolFourierCoeff n f S|
    let A := univ.filter fun S => 0 < c S
    let L := fun t : ℝ => (∑ S∈A,c S^t)^(1/t)
    let m := (A.card : ℝ)
    ∃ j∈A, (∀ S,c S ≤ c j) ∧ c j ≤ L p ∧ L p ≤ m^(1/p)*c j ∧
      L q ≤ L p ∧ L p ≤ m^(1/p-1/q)*L q ∧ (L q=L p ↔ A.card=1) := by
  classical
  intro c A L m
  have hq := hp.trans hpq
  have ne : A.Nonempty := by
    by_contra! h; have all S : c S=0 := by
      have ht : S∉A := by simp [h]
      simpa [A,c] using ht
    apply hf; apply boolFourierCoeff_injective; funext S; change _=boolFourierCoeff n (fun _ => 0) S
    rw [boolFourierCoeff_zero]; exact abs_eq_zero.mp (all S)
  obtain ⟨j,hj,mx⟩ := exists_max_image A c ne
  have up S : c S ≤ c j := by
    by_cases h : S∈A
    · exact mx _ h
    have : c S≤0 := le_of_not_gt (fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩))
    exact this.trans (abs_nonneg _)
  have cj := (mem_filter.mp hj).2
  let Z := fun t : ℝ => ∑ S∈A,c S^t
  have cp S (t : ℝ) : 0 ≤ c S^t := rpow_nonneg (abs_nonneg _) _
  have zp t : 0 < Z t := (rpow_pos_of_pos cj _).trans_le (single_le_sum (fun S _ => cp S t) hj)
  have powL t (ht : 0<t) : L t^t=Z t := by
    dsimp [L,Z]; rw [←rpow_mul (zp t).le,one_div_mul_cancel ht.ne',rpow_one]
  have lp t : 0 < L t := rpow_pos_of_pos (zp t) _
  have peak : c j ≤ L p := (rpow_le_rpow_iff (abs_nonneg _) (lp p).le hp).mp (by
    rw [powL p hp]; exact single_le_sum (fun S _ => cp S p) hj)
  have upper : L p ≤ m^(1/p)*c j := by
    apply (rpow_le_rpow_iff (lp p).le (by positivity) hp).mp
    rw [powL p hp,mul_rpow (by positivity) (abs_nonneg _),←rpow_mul (by positivity : 0≤m),
      one_div_mul_cancel hp.ne',rpow_one]
    calc Z p ≤ ∑ _∈A,c j^p := sum_le_sum fun S _ => rpow_le_rpow (abs_nonneg _) (up S) hp.le
         _ = _ := by rw [sum_const,nsmul_eq_mul]
  have Lcmp (strict : c j < L p) : L q < L p := by
    apply (rpow_lt_rpow_iff (lp q).le (lp p).le hq).mp; rw [powL q hq]
    calc Z q ≤ ∑ S∈A,c S^p*c j^(q-p) := by
           apply sum_le_sum; intro S hS; have h := (mem_filter.mp hS).2
           rw [show q=p+(q-p) by ring,rpow_add h]; ring_nf
           gcongr; exact up S
         _ = Z p*c j^(q-p) := (sum_mul ..).symm
         _ < Z p*(L p)^(q-p) :=
           mul_lt_mul_of_pos_left (rpow_lt_rpow (abs_nonneg _) strict (sub_pos.mpr hpq)) (zp p)
         _ = L p^q := by rw [←powL p hp,←rpow_add (lp p)]; congr 1; ring
  have eqone : L p=c j ↔ A.card=1 := by
    constructor
    · intro h; apply card_eq_one.mpr; refine ⟨j,eq_singleton_iff_unique_mem.mpr ⟨hj,?_⟩⟩
      intro S hS; by_contra neS
      have rem := sum_erase_add (s := A) (fun S => c S^p) hj
      have eq : Z p=c j^p := by rw [←powL p hp,h]
      have le := single_le_sum (fun S _ => cp S p) (mem_erase.mpr ⟨neS,hS⟩ : S∈A.erase j)
      have pos := rpow_pos_of_pos (mem_filter.mp hS).2 p; change _+_=Z p at rem; linarith
    · intro h; obtain ⟨S,hs⟩ := card_eq_one.mp h; have e : j=S := by simpa [hs] using hj
      dsimp only [L]
      rw [hs,sum_singleton,←rpow_mul (abs_nonneg _),mul_one_div_cancel hp.ne',rpow_one,e]
  have mono : L q ≤ L p ∧ (L q=L p ↔ A.card=1) := by
    by_cases one : A.card=1
    · obtain ⟨S,hs⟩ := card_eq_one.mp one
      have eq t (ht : 0<t) : L t=c S := by
        dsimp [L]; rw [hs,sum_singleton,←rpow_mul (abs_nonneg _),
          mul_one_div_cancel ht.ne',rpow_one]
      simp [eq p hp,eq q hq,one]
    · have h := Lcmp (lt_of_le_of_ne peak (fun e => one (eqone.mp e.symm)))
      exact ⟨h.le,iff_of_false h.ne one⟩
  refine ⟨j,hj,up,peak,upper,mono.1,?_,mono.2⟩
  have cmp := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := A) (f := fun S => c S^p)
    ((one_le_div hp).mpr hpq.le) (fun S _ => cp S p)
  have ex S : (c S^p)^(q/p)=c S^q := by rw [←rpow_mul (abs_nonneg _)]; congr 1; field_simp
  simp_rw [ex] at cmp
  apply (rpow_le_rpow_iff (lp p).le (by positivity) hq).mp
  rw [mul_rpow (by positivity) (lp q).le,←rpow_mul (by positivity : 0≤m),powL q hq]
  rw [show (1/p-1/q)*q=q/p-1 by field_simp]; dsimp only [L]; rw [←rpow_mul (zp p).le]
  simpa only [one_div_mul_eq_div] using cmp

end BooleanCube
