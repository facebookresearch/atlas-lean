/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Filter Topology Set

private def saved {s : ℕ} (w q : Fin s → ℝ) (n : ℕ) := ∑ i,w i*((n:ℝ)*q i^n)

private theorem fades {s : ℕ} (w q : Fin s → ℝ) (box : ∀ i, q i ∈ Ioo (0 : ℝ) 1) :
    Tendsto (saved w q) atTop (𝓝 0) := by
  have h i := (tendsto_self_mul_const_pow_of_abs_lt_one
    (show |q i|<1 by rw [abs_of_pos (box i).1]; exact (box i).2)).const_mul (w i)
  change Tendsto (fun n : ℕ => ∑ i,w i*((n:ℝ)*q i^n)) atTop (𝓝 0)
  simpa only [mul_zero,sum_const_zero] using tendsto_finsetSum univ (fun i _ => h i)

private theorem buildBands (H m : ℕ) : ∃ w q : Fin (m+1) → ℝ,
    (∀ i,0<w i ∧ q i ∈ Ioo (0:ℝ) 1) ∧ (∑ i,w i)=1 ∧ ∃ g b : ℕ → ℕ,
    ∀ i<m,H<g i ∧ g i<b i ∧ 1<saved w q (g i) ∧ saved w q (b i)<1 ∧ ∀ j < i,b j<g i := by
  induction m with
  | zero => exact ⟨fun _ => 1,fun _ => 1/2,by intro i; norm_num,by simp,
      fun _ => 0,fun _ => 0,by omega⟩
  | succ m ih =>
    obtain ⟨w,q,box,unit,g,b,ok⟩ := ih
    have safe (i : Fin m) : ∀ᶠ t : ℝ in 𝓝 0,
        1<(1-t)*saved w q (g i) ∧ (1-t)*saved w q (b i)+t*b i<1 := by
      have a : ContinuousAt (fun t : ℝ => (1-t)*saved w q (g i)) 0 := by fun_prop
      have z : ContinuousAt (fun t : ℝ => (1-t)*saved w q (b i)+t*b i) 0 := by fun_prop
      exact (continuousAt_const.eventually_lt a (by simpa using (ok i i.isLt).2.2.1)).and
        (z.eventually_lt continuousAt_const (by simpa using (ok i i.isLt).2.2.2.1))
    have allSafe := (eventually_all.mpr safe).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
    have pos : ∀ᶠ t : ℝ in 𝓝[>] 0,0<t := self_mem_nhdsWithin
    have lt1 := (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono
      (nhdsWithin_le_nhds (s:=Ioi 0))
    obtain ⟨t,hs,pt,ut⟩ := (allSafe.and (pos.and lt1)).exists
    let B := ∑ i : Fin m,b i
    obtain ⟨k,hk⟩ := exists_nat_gt (2/t)
    let N := max k (max H B)+1
    have npos : (0:ℝ)<N := by exact_mod_cast (show 0<N by dsimp only [N]; omega)
    have large : 2<t*N := by
      have kn : (k:ℝ)≤N := by exact_mod_cast (show k≤N by dsimp only [N]; omega)
      linarith only [(div_lt_iff₀ pt).mp (hk.trans_le kn)]
    let R := 1-1/(4*(N:ℝ))
    have one : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by dsimp only [N]; omega)
    have frac : 0<1/(4*(N:ℝ)) := by positivity
    have bound : 1/(4*(N:ℝ))≤1/4 := by apply (div_le_iff₀ (by positivity)).mpr; linarith
    have pr : 0<R := by dsimp only [R]; linarith
    have ur : R<1 := by dsimp only [R]; linarith
    have rn : 3/4≤R^N := by
      have z := one_add_mul_le_pow (show -2≤ -(1/(4*(N:ℝ))) by linarith) N
      have id : (N:ℝ)*(1/(4*(N:ℝ)))=1/4 := by field_simp
      dsimp only [R]; rw [sub_eq_add_neg]; linarith only [z,id]
    let W : Fin (m+1+1) → ℝ := Fin.cons t (fun i => (1-t)*w i)
    let Q : Fin (m+1+1) → ℝ := Fin.cons R q
    have valid i : 0<W i ∧ Q i ∈ Ioo (0:ℝ) 1 := by
      refine Fin.cases ⟨pt,pr,ur⟩ (fun l => ⟨mul_pos (sub_pos.mpr ut) (box l).1,(box l).2⟩) i
    have total : (∑ i,W i)=1 := by
      rw [Fin.sum_univ_succ]; simp only [W,Fin.cons_zero,Fin.cons_succ]; rw [←mul_sum,unit]; ring
    have mix j : saved W Q j=(1-t)*saved w q j+t*(j*R^j) := by
      unfold saved; rw [Fin.sum_univ_succ]; simp only [W,Q,Fin.cons_zero,Fin.cons_succ,mul_assoc]
      rw [←mul_sum,add_comm]
    have nn j : 0≤saved w q j := sum_nonneg fun i _ => mul_nonneg (box i).1.le
      (mul_nonneg (by positivity) (pow_nonneg (box i).2.1.le _))
    have bright : 1<saved W Q N := by
      rw [mix]; nlinarith only [large,mul_nonneg (sub_nonneg.mpr ut.le) (nn N),
        mul_nonneg (mul_nonneg pt.le npos.le) (sub_nonneg.mpr rn)]
    obtain ⟨K,cold⟩ := eventually_atTop.mp ((fades W Q (fun i => (valid i).2)).eventually_lt_const
      (by norm_num : (0:ℝ)<1))
    let M := max K N+1
    refine ⟨W,Q,valid,total,fun i => if i<m then g i else N,fun i => if i<m then b i else M,?_⟩
    intro i hi
    by_cases old : i<m
    · simp only [ite_eq_left old]; obtain ⟨a,z,_,_,prev⟩ := ok i old
      obtain ⟨hg,hb⟩ := hs ⟨i,old⟩; rw [mix,mix]
      refine ⟨a,z,?_,?_,fun j hj => by simpa [hj.trans old] using prev j hj⟩
      · exact lt_add_of_lt_of_nonneg hg (by positivity)
      · have h := mul_le_mul_of_nonneg_left (pow_le_one₀ pr.le ur.le (n:=b i))
          (show 0≤t*(b i:ℝ) by positivity)
        change (1-t)*saved w q (b i)+t*(b i:ℝ)<1 at hb; linarith only [h,hb]
    · have im : i=m := by omega
      simp only [ite_eq_right old]
      refine ⟨by dsimp only [N]; omega,by dsimp only [M]; omega,bright,
        cold M (by dsimp only [M]; omega),?_⟩
      intro j hj; have jm : j<m := by omega
      rw [ite_eq_left jm]; have le : b j≤B := single_le_sum (fun i _ => Nat.zero_le (b (i:Fin m)))
        (mem_univ (⟨j,jm⟩ : Fin m)); dsimp only [N]; omega

/-- **Profitable pooled inspections can recur in arbitrarily many separated size ranges.**
A batch draws a hidden quality stratum once. Its items are independently sound with the
stratum's probability $q$. One inspection clears the entire pool if every item is sound;
otherwise all $n$ items also receive separate inspections. Compare this plan with $n$
individual inspections. For any requested number $m+2$ of profitable sizes and any
starting horizon $H$, a finite law with positive weights and strictly interior soundness
rates has ordered profitable sizes above $H$, each followed by a strictly losing size
before the next profitable one. The same stratum law is used at every size. Expected
savings are the expected number of individual inspections avoided minus one pool check.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent quality draws within a
fixed stratum. The construction with arbitrarily many profitable ranges is proved here. -/
theorem separated_pooling_savings (m H : ℕ) : ∃ w q : Fin (m+3) → ℝ,
    (∀ i,0<w i ∧ q i ∈ Ioo (0:ℝ) 1) ∧ (∑ i,w i)=1 ∧ ∃ g b : ℕ → ℕ,
    ∀ i<m+2,H<g i ∧ g i<b i ∧ (1:ℝ)<∑ j,w j*((g i:ℝ)*q j^(g i)) ∧
      (∑ j,w j*((b i:ℝ)*q j^(b i)))<1 ∧ ∀ j < i,b j<g i := buildBands H (m+2)

end MathlibExt.Probability
