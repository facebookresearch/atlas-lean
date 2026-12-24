/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BooleanCube
public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Real StatMech.Probability

private lemma restricted_test {n : ℕ} (A : Finset (BoolCube n)) (h : BoolCube n → ℝ)
    {u v : ℝ} (du : u.HolderConjugate v) :
    (𝔼 x, (if x∈A then (1:ℝ) else 0)*h x) ≤
      ((A.card:ℝ)/Fintype.card (BoolCube n))^(1/u)*bnt_qnorm v h := by
  classical
  let N : ℝ := Fintype.card (BoolCube n); have np : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  let H := Real.inner_le_Lp_mul_Lq univ (fun x : BoolCube n => if x∈A then (1:ℝ) else 0) h du
  have mass : (∑ x : BoolCube n, |if x∈A then (1:ℝ) else 0|^u)=(A.card:ℝ) := by
    have bit (x : BoolCube n) : |if x∈A then (1:ℝ) else 0|^u=if x∈A then 1 else 0 := by
      by_cases h : x∈A <;> simp [h,Real.zero_rpow du.ne_zero]
    simp only [bit]; simp
  rw [mass] at H
  simp only [bnt_qnorm,bnt_qnormPow,bnt_uexp_eq_expect,Fintype.expect_eq_sum_div_card]
  change _/N ≤ ((A.card:ℝ)/N)^(1/u)*(_/N)^(1/v)
  rw [div_rpow (by positivity) np.le,
    div_rpow (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _) np.le,
    div_mul_div_comm, ← rpow_add np,
    show 1/u+1/v=1 by simpa only [one_div] using du.inv_add_inv_eq_one,
    rpow_one]
  exact div_le_div_of_nonneg_right H np.le

/-- **Noisy two-set expansion with unequal volumes.**
In the uniform Boolean cube, let two sets have volumes $e^{-a^2/2}$ and $e^{-b^2/2}$,
with $0\le b\le a$. Draw a noisy pair with coordinate correlation $0\le r\le1$ and
$r a\le b$. The probability of the first input landing in the first set and the second
in the second set is at most $\exp(-(a^2-2rab+b^2)/(2(1-r^2)))$ for $r<1$. At $r=1$
the volumes coincide and the bound is their common value.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Generalized Small-Set Expansion Theorem, displayed upper bound, p. 285, for
correlation below one. At correlation one the hypotheses force $b = r a = a$, and the bound is
the volume $e^{-a^2/2}$ of the first set (Remark 10.2, p. 285 (not read; unverified)). -/
theorem unequal_volume_noise_expansion {n : ℕ} (A B : Finset (BoolCube n)) (a b r : ℝ)
    (ha : 0 ≤ a) (ba : b ≤ a) (hr : 0 ≤ r) (rmax : r ≤ 1) (lo : r * a ≤ b)
    (volA : (A.card : ℝ) / Fintype.card (BoolCube n) = exp (-(a ^ 2) / 2))
    (volB : (B.card : ℝ) / Fintype.card (BoolCube n) = exp (-(b ^ 2) / 2)) :
    let f := fun x => if x ∈ B then (1:ℝ) else 0
    (𝔼 x, (if x∈A then (1:ℝ) else 0)*boolNoiseOp r f x) ≤
      (if r = 1 then exp (-(a^2)/2) else exp (-(a^2-2*r*a*b+b^2)/(2*(1-r^2)))) := by
  classical
  intro f
  let test (U : Finset (BoolCube n)) (x : BoolCube n) : ℝ := if x∈U then 1 else 0
  have avg U : (𝔼 x,test U x)=(U.card:ℝ)/Fintype.card (BoolCube n) := by
    simp [test,Fintype.expect_eq_sum_div_card]
  have norm (p : ℝ) (pp : 0<p) : bnt_qnorm p f=exp ((-(b^2)/2)*(1/p)) := by
    rw [exp_mul, ← volB]; unfold bnt_qnorm bnt_qnormPow; rw [bnt_uexp_eq_expect, ← avg]
    congr 1; apply expect_congr rfl; intro x _
    by_cases e : x∈B <;> simp [f,test,e,Real.zero_rpow pp.ne']
  rcases rmax.eq_or_lt with ep|rr
  · subst r; rw [ite_eq_left rfl,boolNoiseOp_one, ← volA, ← avg]
    apply expect_le_expect; intro x _; by_cases m : x∈A <;> by_cases l : x∈B <;> simp [test,f,m,l]
  rw [ite_eq_right rr.ne]
  have pos := sub_pos.mpr rr
  have den : 0<1-r^2 := by nlinarith [mul_pos pos (show 0<1+r by linarith)]
  rcases hr.eq_or_lt with zr|rp
  · subst r; rw [boolNoiseOp_zero, ← expect_mul]; change _≤_
    change (𝔼 x,test A x)*(𝔼 x,test B x)≤_
    rw [avg,avg,volA,volB, ← exp_add]; apply exp_le_exp.mpr; apply le_of_eq; ring
  rcases lo.eq_or_lt with e|gap
  · subst b; have ub x : boolNoiseOp r f x≤1 := by
      rw [← bnt_noiseOp_eq_boolNoiseOp]; change (∑ y,bnt_noiseKernel r x y*f y)≤1
      have one : (∑ y,bnt_noiseKernel r x y*(1:ℝ))=1 := by
        change bnt_noiseOp r (fun _ => 1) x=1; rw [bnt_noiseOp_eq_boolNoiseOp,boolNoiseOp_const]
      rw [← one]; apply sum_le_sum; intro y _; apply mul_le_mul_of_nonneg_left
      · dsimp [f]; split_ifs <;> norm_num
      · dsimp [bnt_noiseKernel]; apply prod_nonneg; intro i _; split_ifs <;> linarith
    apply (expect_le_expect (g := test A) (fun x _ => by
      by_cases e : x∈A <;> simp [test,e,ub])).trans
    rw [avg,volA]; apply exp_le_exp.mpr; apply le_of_eq; field_simp; ring
  have ap : 0<a := by nlinarith [mul_nonneg hr ha]
  have bp : 0<b := (mul_nonneg hr ha).trans_lt gap
  have d : 0<a-r*b := by nlinarith [mul_nonneg hr (sub_nonneg.mpr ba),mul_pos pos ap]
  let R := r*(b-r*a)/(a-r*b); let S := r*(a-r*b)/(b-r*a)
  have Rp : 0<R := div_pos (mul_pos rp (sub_pos.mpr gap)) d
  have Sp : 0<S := div_pos (mul_pos rp d) (sub_pos.mpr gap)
  have rs : R*S=r^2 := by dsimp only [R,S]; field_simp
  have du : (1+R).HolderConjugate (1+1/R) := by
    apply holderConjugate_iff.mpr; refine ⟨by linarith,?_⟩; field_simp; ring
  have le : 1+S≤1+1/R := by
    have h : S≤1/R := (le_div_iff₀ Rp).mpr (by nlinarith only [rs,den])
    linarith
  have HC := hypercontractivity_theorem f (p := 1+S) (q := 1+1/R) (ρ := r) (by linarith) le hr (by
    simp only [add_sub_cancel_left,one_div,div_inv_eq_mul]; rw [mul_comm,rs,sqrt_sq hr])
  apply (restricted_test A (boolNoiseOp r f) du).trans; rw [volA]
  apply LE.le.trans (mul_le_mul_of_nonneg_left HC (by positivity))
  rw [norm _ (by linarith), ← exp_mul, ← exp_add]; apply exp_le_exp.mpr; apply le_of_eq
  have er : 1+R=a*(1-r^2)/(a-r*b) := by dsimp only [R]; field_simp; ring
  have es : 1+S=b*(1-r^2)/(b-r*a) := by dsimp only [S]; field_simp; ring
  rw [er,es]; field_simp; ring

end BooleanCube
