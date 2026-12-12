/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Optimal single-threshold design for unbiased ordered score readouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, unbiased finite sampling of an oracle mean, p. 24; §3.5.4, second-moment bounds, pp.
68–69. Vadhan studies bounded oracle scores and the variance of averages. The single-threshold
observation, joint design and risk optimum are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OneThresholdScoreDesign
open Finset

/-- **Prefix score at an ordered level.** Add the increments of every crossed
boundary to the baseline. There are $n+1$ score levels and $n$ possible single-boundary probes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, unbiased finite sampling of an oracle mean, p. 24; §3.5.4, second-moment bounds, pp.
68–69. Vadhan considers finite oracle scores. This ordered score scale is defined here. -/
noncomputable def score {n : ℕ} (b : ℝ) (v : Fin n → ℝ) (k : ℕ) :=
  b+∑ i,if i.val<k then v i else 0

/-- **Forced jump of an unbiased boundary payment.** Choose one boundary from a probability vector
that is the same at every level, pay its offset on either outcome, and add its jump when crossed.
The expected payment equals the reported level's score at every level exactly when the mean offset
is the baseline and each probability times its jump equals that boundary's score increment. The
identity also holds algebraically for other real weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, unbiased finite sampling of an oracle mean, p. 24; §3.5.4, second-moment bounds, pp.
68–69. Vadhan estimates finite averages from random measurements. This single-threshold
unbiasedness test is proved here. -/
theorem unbiased {n : ℕ} (b : ℝ) (v p u d : Fin n → ℝ) :
    (∀ k≤n,(∑ i,p i*(u i+if i.val<k then d i else 0))=score b v k) ↔
      (∑ i,p i*u i)=b ∧ ∀ i,p i*d i=v i := by
  classical
  let F := fun (v : Fin n → ℝ) k ↦ ∑ i,if i.val<k then v i else 0
  have diff (v : Fin n → ℝ) (j : Fin n) : F v (j.val+1)-F v j.val=v j := by
    dsimp [F]; rw [← sum_sub_distrib,sum_eq_single j]
    · simp
    · intro i _ ne; have h : i.val<j.val+1 ↔ i.val<j.val := by have eq := Fin.val_ne_of_ne ne; omega
      simp [h]
    · simp
  have form k : (∑ i,p i*(u i+if i.val<k then d i else 0))=(∑ i,p i*u i)+F (fun i ↦ p i*d i) k := by
    simp [F,mul_add,mul_ite,sum_add_distrib]
  simp_rw [form]; constructor
  · intro all; have base : (∑ i,p i*u i)=b := by simpa [F,score] using all 0 (Nat.zero_le _)
    refine ⟨base,?_⟩; intro i; have a := all i.val i.isLt.le; have z := all (i.val+1) i.isLt
    change _=b+F v _ at a z; linarith only [a,z,diff (fun i ↦ p i*d i) i,diff v i]
  · rintro ⟨base,jump⟩ k _; simp [base,jump,F,score]

/-- **Joint optimum for threshold choice and payment offsets.** Fix a finite level law and strictly
increasing scores on a nonempty boundary grid. Choose the probe independently of the level; optimize
over payments unbiased at every level. Assume both answers have positive prior probability at every
boundary. Write $s_i$ for the increment times the standard deviation of its answer and $W$ for their
sum. The optimal probe probabilities are $s_i/W$; conditional mean payments at the separate
boundaries are all the prior mean score. The exact second-moment excess has two nonnegative squared
terms and detects equality. For estimators unbiased at each level, subtracting the same prior second
score moment gives mean squared error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, unbiased finite sampling of an oracle mean, p. 24; §3.5.4, second-moment bounds, pp.
68–69. Vadhan analyzes averages and second moments of sampled scores. The joint one-probe design,
offsets and risk identity are proved here. -/
theorem optimum {n : ℕ} [NeZero n] (π : Fin (n + 1) → ℝ) (unit : (∑ k, π k) = 1)
    (v : Fin n → ℝ) (inc : ∀ i, 0 < v i) (b : ℝ) :
    let F := fun i : Fin n ↦ ∑ k,if i.val<k.val then π k else 0
    let μ := ∑ k,π k*score b v k.val
    let w := fun i ↦ v i*Real.sqrt (F i*(1-F i)); let W := ∑ i,w i
    let second := fun (p u d : Fin n → ℝ) ↦
      ∑ i,p i*(∑ k,π k*(u i+(if i.val<k.val then d i else 0))^2)
    (∀ i,0<F i ∧ F i<1) →
    let best := fun i ↦ w i/W; let jump := fun i ↦ v i/best i; let off := fun i ↦ μ-F i*jump i
    (∀ i,0<best i) ∧ (∑ i,best i)=1 ∧ (∑ i,best i*off i)=b ∧ (∀ i,best i*jump i=v i) ∧
      ∀ (p u d : Fin n → ℝ),(∀ i,0<p i) → (∑ i,p i)=1 → (∑ i,p i*u i)=b →
        (∀ i,p i*d i=v i) → μ^2+W^2≤second p u d ∧
          (second p u d=μ^2+W^2 ↔ p=best ∧ u=off ∧ d=jump) ∧ second best off jump=μ^2+W^2 := by
  classical
  intro F μ w W second interior best jump off
  have wp i : 0<w i := mul_pos (inc i)
    (Real.sqrt_pos_of_pos (mul_pos (interior i).1 (sub_pos.mpr (interior i).2)))
  have total : 0<W := sum_pos (fun i _ ↦ wp i) univ_nonempty
  have bp i : 0<best i := div_pos (wp i) total
  have bs : (∑ i,best i)=1 := by dsimp [best]; rw [← sum_div]; exact div_self total.ne'
  have bj i : best i*jump i=v i := by dsimp only [jump]; field_simp [(bp i).ne']
  have mean : μ=b+∑ i,F i*v i := by
    dsimp [μ,score]; simp_rw [mul_add,sum_add_distrib,← sum_mul,unit,one_mul,mul_sum]; rw [sum_comm]
    congr 1; apply sum_congr rfl; intro i _; dsimp [F]; rw [sum_mul]
    apply sum_congr rfl; intro k _; split_ifs <;> ring
  have offsets : (∑ i,best i*off i)=b := by
    have cell i : best i*off i=best i*μ-F i*v i := by dsimp [off]; rw [← bj i]; ring
    simp_rw [cell,sum_sub_distrib,← sum_mul,bs,one_mul]; linarith only [mean]
  have gap (p u d : Fin n → ℝ) (pos : ∀ i,0<p i) (one : (∑ i,p i)=1)
      (ub : (∑ i,p i*u i)=b) (eq : ∀ i,p i*d i=v i) :
      second p u d=μ^2+W^2+(∑ i,p i*(u i+F i*d i-μ)^2)+∑ i,(w i-W*p i)^2/p i := by
    let c := fun i ↦ u i+F i*d i
    have cm : (∑ i,p i*c i)=μ := by
      have e i : p i*c i=p i*u i+F i*v i := by dsimp [c]; rw [← eq]; ring
      simp_rw [e,sum_add_distrib,ub]; exact mean.symm
    have cond i : (∑ k,π k*(u i+(if i.val<k.val then d i else 0))^2)=
        (c i)^2+F i*(1-F i)*(d i)^2 := by
      have e k : π k*(u i+(if i.val<k.val then d i else 0))^2=π k*(u i)^2+
          (if i.val<k.val then π k else 0)*(2*u i*d i+(d i)^2) := by split_ifs <;> ring
      dsimp [F,c]; simp_rw [e,sum_add_distrib,← sum_mul,unit,one_mul]; ring
    have cell i : p i*((c i)^2+F i*(1-F i)*(d i)^2)=p i*(c i-μ)^2+(w i-W*p i)^2/p i+
        2*μ*(p i*c i)-μ^2*p i+2*W*w i-W^2*p i := by
      have sq : (w i)^2=(v i)^2*(F i*(1-F i)) := by
        dsimp [w]; rw [mul_pow,Real.sq_sqrt
          (mul_nonneg (interior i).1.le (sub_nonneg.mpr (interior i).2.le))]
      field_simp [(pos i).ne']; linear_combination (v i+p i*d i)*(F i*(1-F i))*(eq i)-sq
    dsimp only [second]; simp_rw [cond,cell]
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,one,cm]; change _+2*W*W-W^2*1=_; ring
  refine ⟨bp,bs,offsets,bj,?_⟩; intro p u d pos one ub eq
  have z := gap p u d pos one ub eq; have opt := gap best off jump bp bs offsets bj
  have z1 i : 0≤p i*(u i+F i*d i-μ)^2 := mul_nonneg (pos i).le (sq_nonneg _)
  have z2 i : 0≤(w i-W*p i)^2/p i := div_nonneg (sq_nonneg _) (pos i).le
  have base : second best off jump=μ^2+W^2 := by
    have a i : off i+F i*jump i-μ=0 := by dsimp [off]; ring
    have g i : w i-W*best i=0 := by dsimp [best]; field_simp [total.ne']; ring
    simpa only [a,g,zero_pow (by decide : 2≠0),mul_zero,zero_div,sum_const_zero,add_zero] using opt
  refine ⟨by linarith [sum_nonneg (s := univ) (fun i _ ↦ z1 i),
    sum_nonneg (s := univ) (fun i _ ↦ z2 i)],?_,base⟩
  constructor
  · intro yes; rw [yes] at z
    have each1 := sum_nonneg (s := univ) (fun i _ ↦ z1 i)
    have each2 := sum_nonneg (s := univ) (fun i _ ↦ z2 i)
    have h1 := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ z1 i)).mp (by linarith only [z,each1,each2])
    have h2 := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ z2 i)).mp (by linarith only [z,each1,each2])
    have ep : p=best := by
      funext i; change p i=w i/W; apply (eq_div_iff total.ne').mpr
      have h := (div_eq_zero_iff.mp (h2 i (mem_univ _))).resolve_right (pos i).ne'
      rw [mul_comm]; exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h)).symm
    subst p; have ed : d=jump := by
      funext i; exact mul_left_cancel₀ (bp i).ne' ((eq i).trans (bj i).symm)
    subst d; refine ⟨rfl,?_,rfl⟩; funext i; dsimp [off]
    have h := (mul_eq_zero.mp (h1 i (mem_univ _))).resolve_left (bp i).ne'
    linarith only [sq_eq_zero_iff.mp h]
  · rintro ⟨rfl,rfl,rfl⟩; exact base

end MathlibExt.Probability.OneThresholdScoreDesign
