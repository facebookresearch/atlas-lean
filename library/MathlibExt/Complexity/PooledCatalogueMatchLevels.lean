/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **Conditional catalogue matches conceal a discrete odd-ratio family of overall match rates.**
Each of two label blocks has $m=2n+1$ labels. Two positive catalogues have uniform
pooled mass; at each label their masses can thus be written $(1\pm x)/(2m)$. Draw one label
independently from each catalogue and, on a match, keep only its label, with each second-block
label twice as likely as a first-block label. In units of $(2m)^{-2}$ the per-label match masses
must be $c$ and $2c$. The full feasible set of $c$ is indexed by proper ratios of positive odd
integers up to $m$. In particular even the discarded match frequency, $3c/(4m)$, need not be
unique; the number of its isolated possibilities is unbounded with the alphabet.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), p. 38, uses independent-sample collision
probabilities. The hidden two-catalogue match frequencies are proved here. -/
theorem pooled_catalogue_match_levels (n : ℕ) (c : ℝ) :
    let m := 2*n+1
    let fit := ∃ x y : Fin m → ℝ,(∀ i,|x i|<1 ∧ |y i|<1 ∧ 1-(x i)^2=c ∧ 1-(y i)^2=2*c) ∧
      (∑ i,x i)+(∑ i,y i)=0
    fit ↔ ∃ k l : ℕ,k<l ∧ l≤n ∧ let r := (2*(k:ℝ)+1)/(2*l+1)
      c=(1-r^2)/(2-r^2) := by
  classical
  intro m fit
  have count (v : Fin m → ℝ) (a : ℝ) (pa : 0≤a) (h : ∀ i,(v i)^2=a^2) :
      ∃ k≤n, |∑ i,v i|=(2*(k:ℝ)+1)*a := by
    let S := univ.filter (fun i => 0≤v i)
    have id i : v i=(if i∈S then a else -a) := by
      have eq : v i=a ∨ v i= -a := sq_eq_sq_iff_eq_or_eq_neg.mp (h i)
      have sq : |v i|=a := eq.elim (fun e => by rw [e,abs_of_nonneg pa])
        (fun e => by rw [e,abs_neg,abs_of_nonneg pa])
      by_cases pos : 0≤v i
      · simpa [S,pos,abs_of_nonneg pos] using sq
      · simpa [S,pos,abs_of_neg (lt_of_not_ge pos)] using congrArg Neg.neg sq
    have sum : (∑ i,v i)=(2*(S.card:ℝ)-m)*a := by
      have step i : v i=(if i∈S then 2*a else 0)-a := by rw [id]; split_ifs <;> ring
      rw [sum_congr rfl (fun i _ => step i),sum_sub_distrib]; simp [nsmul_eq_mul]; ring
    have bound := card_le_univ S; rw [Fintype.card_fin] at bound
    by_cases lo : S.card≤n
    · refine ⟨n-S.card,by omega,?_⟩; rw [sum,abs_mul,abs_of_nonneg pa]
      have cast : (S.card:ℝ)≤n := by exact_mod_cast lo
      dsimp only [m]; push_cast; rw [Nat.cast_sub lo,abs_of_nonpos (by linarith only [cast])]; ring
    · have big : n+1≤S.card := by omega
      refine ⟨S.card-(n+1),by dsimp only [m] at bound; omega,?_⟩; rw [sum,abs_mul,abs_of_nonneg pa]
      dsimp only [m]; push_cast; rw [Nat.cast_sub big]; push_cast
      have h : (n:ℝ)+1 ≤ (S.card:ℝ) := by exact_mod_cast big
      rw [abs_of_nonneg (by linarith only [h])]; ring
  constructor
  · rintro ⟨x,y,law,balance⟩
    let a := sqrt (1-c); let b := sqrt (1-2*c)
    have bound : 0≤1-2*c := by
      linarith only [(law ⟨0,by dsimp [m]; omega⟩).2.2.2,
        sq_nonneg (y ⟨0,by dsimp [m]; omega⟩)]
    have pos : 0<c := by
      let i : Fin m := ⟨0,by dsimp only [m]; omega⟩
      have cap := abs_lt.mp (law i).1
      nlinarith only [(law i).2.2.1,mul_pos (sub_pos.mpr cap.2)
        (show 0<1+x i by linarith only [cap.1])]
    have sa : a^2=1-c := sq_sqrt (by linarith only [bound]); have sb : b^2=1-2*c := sq_sqrt bound
    have pa : 0<a := sqrt_pos.mpr (by linarith only [bound]); have pb : 0≤b := sqrt_nonneg _
    obtain ⟨k,hk,xsum⟩ := count x a pa.le (fun i => by linarith only [sa,(law i).2.2.1])
    obtain ⟨l,hl,ysum⟩ := count y b pb (fun i => by linarith only [sb,(law i).2.2.2])
    have eq : (2*(k:ℝ)+1)*a=(2*(l:ℝ)+1)*b := by
      rw [←xsum,←ysum,show (∑ i,x i)= -(∑ i,y i) by linarith only [balance],abs_neg]
    have less : b<a := by nlinarith only [pos,sa,sb,pa,pb,sq_nonneg (b-a)]
    have lp : 0<2*(l:ℝ)+1 := by positivity
    have kl : k<l := by
      by_contra! h; have he : (l:ℝ)≤k := by exact_mod_cast h
      nlinarith only [eq,mul_lt_mul_of_pos_left less lp,mul_le_mul_of_nonneg_right he pa.le]
    refine ⟨k,l,kl,hl,?_⟩; let r := (2*(k:ℝ)+1)/(2*l+1)
    have rel : r*a=b := by dsimp only [r]; field_simp; linarith only [eq]
    have cap : r<1 := (div_lt_one lp).mpr (by exact_mod_cast (show 2*k+1<2*l+1 by omega))
    have pr : 0<r := div_pos (by positivity) lp
    change c=(1-r^2)/(2-r^2)
    have den : 0<2-r^2 := by
      nlinarith only [mul_pos (sub_pos.mpr cap) (add_pos pr zero_lt_one)]
    apply (eq_div_iff den.ne').mpr
    have s := congrArg (·^2) rel; rw [mul_pow,sa,sb] at s; linarith only [s]
  · rintro ⟨k,l,kl,hl,eq⟩; let r := (2*(k:ℝ)+1)/(2*l+1)
    have lp : 0<2*(l:ℝ)+1 := by positivity
    have pr : 0<r := div_pos (by positivity) lp
    have cap : r<1 := (div_lt_one lp).mpr (by exact_mod_cast (show 2*k+1<2*l+1 by omega))
    let a := 1/sqrt (2-r^2)
    have d : 1<2-r^2 := by nlinarith only [mul_pos (sub_pos.mpr cap) (add_pos pr zero_lt_one)]
    have rt : 1<sqrt (2-r^2) := by simpa only [sqrt_one] using sqrt_lt_sqrt zero_le_one d
    have pa : 0<a := one_div_pos.mpr (zero_lt_one.trans rt)
    have ua : a<1 := (div_lt_one (zero_lt_one.trans rt)).mpr rt
    have sq : a^2=1/(2-r^2) := by
      dsimp only [a]; rw [div_pow,one_pow,sq_sqrt (by linarith only [d])]
    let w := fun (h : ℕ) (i : Fin m) => if i.val<n+1+h then (1:ℝ) else -1
    have add h (hcap : h≤n) : (∑ i,w h i)=2*h+1 := by
      have step i : w h i=(if i.val<n+1+h then (2:ℝ) else 0)-1 := by
        dsimp only [w]; split_ifs <;> norm_num
      rw [sum_congr rfl (fun i _ => step i),sum_sub_distrib,
        Fin.sum_univ_eq_sum_range (fun i => if i<n+1+h then (2:ℝ) else 0),←sum_filter]
      have A : (range m).filter (·<n+1+h)=range (n+1+h) := by ext; simp [m]; omega
      simp [A,m,nsmul_eq_mul]; ring
    refine ⟨fun i => w k i*a,fun i => -(w l i*(r*a)),?_,?_⟩
    · intro i; change c=(1-r^2)/(2-r^2) at eq; have p := mul_pos pr pa
      have s : r*a<1 := (show r*a<a by linarith only [mul_lt_mul_of_pos_right cap pa]).trans ua
      have ab j : |w j i|=1 := by
        dsimp only [w]; split_ifs <;> norm_num
      have ws j : (w j i)^2=1 := by
        dsimp only [w]; split_ifs <;> norm_num
      simp only [abs_mul,abs_neg,ab,abs_of_pos pa,abs_of_pos pr,one_mul,neg_sq,mul_pow,ws,sq]
      refine ⟨ua,s,?_,?_⟩ <;> rw [eq] <;> field_simp <;> ring
    · simp_rw [sum_neg_distrib,←sum_mul,add _ (kl.le.trans hl),add _ hl]
      dsimp only [r]; field_simp; ring

end MathlibExt.Probability
