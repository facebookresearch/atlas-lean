/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set Real
open scoped BigOperators

private theorem inverseLogShift (a : ℝ) (pa : 0 < a) :
    ∃ X : ℝ → ℝ, Continuous X ∧ StrictMono X ∧ ∀ z,0<X z ∧ log (X z)-a/X z=z := by
  let F := fun y : ℝ => y-a*exp (-y)
  have inc : StrictMono F := by
    intro x y xy; dsimp only [F]
    linarith only [xy,mul_lt_mul_of_pos_left (exp_lt_exp.mpr (neg_lt_neg xy)) pa]
  have ct : Continuous F := by dsimp only [F]; fun_prop
  have sur (z : ℝ) : ∃ y,F y=z := by
    let h := max z 0+a; have hi : z≤h := by dsimp only [h]; linarith only [le_max_left z 0,pa]
    have pos : 0≤h := by dsimp only [h]; linarith only [le_max_right z 0,pa]
    have upper : z≤F h := by
      dsimp only [F]
      have e := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr pos)) pa.le
      dsimp only [h] at *; linarith only [e,le_max_left z 0]
    obtain ⟨x,_,v⟩ := intermediate_value_Icc hi ct.continuousOn
      ⟨show F z≤z by dsimp only [F]; linarith only [mul_pos pa (exp_pos (-z))],upper⟩
    exact ⟨x,v⟩
  let E := StrictMono.orderIsoOfRightInverse F inc (fun z => (sur z).choose)
    (fun z => (sur z).choose_spec)
  refine ⟨fun z => exp (E.symm z),continuous_exp.comp E.symm.continuous,
    fun _ _ h => exp_lt_exp.mpr (E.symm.strictMono h),fun z => ⟨exp_pos _,?_⟩⟩
  rw [log_exp,div_eq_mul_inv,←exp_neg]; exact E.apply_symm_apply z

/-- **A scalar shift identifies the symmetric relative-entropy centroid.**
A nonempty finite family of strictly positive categorical laws with strictly positive weights
summing to one has weighted arithmetic mean mass $a_i$ and mean log mass $L_i$ per letter.
Among strictly positive laws the weighted sum of the forward and reverse KL divergences has
one minimizer $x$. It solves
$\log x_i-a_i/x_i=L_i+c$ with a common normalizing shift. The excess loss at $q$ is
a sum of two nonnegative terms per letter, with equality only at the centroid.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.22(c), p. 320, asks for a KL interpretation of entropy for a
cube density. The normalized minimizer of the sum of forward and reverse finite relative
entropies is proved here. -/
theorem symmetric_entropy_centroid {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (w : J → ℝ) (p : J → I → ℝ) (pw : ∀ j, 0 < w j) (sw : ∑ j, w j = 1)
    (pp : ∀ j i, 0 < p j i) (sp : ∀ j, ∑ i, p j i = 1) :
    let a := fun i => ∑ j,w j*p j i; let L := fun i => ∑ j,w j*log (p j i)
    let ok := fun q : I → ℝ => (∀ i,0<q i) ∧ (∑ i,q i)=1
    let Jloss := fun q : I → ℝ => ∑ j,w j*(∑ i,(p j i-q i)*(log (p j i)-log (q i)))
    ∃ c x,ok x ∧ (∀ i,log (x i)-a i/x i=L i+c) ∧
      (∀ k y,ok y → (∀ i,log (y i)-a i/y i=L i+k) → k=c ∧ y=x) ∧ ∀ q,ok q →
        let R := fun i => q i/x i
        Jloss q-Jloss x=(∑ i,(x i*(R i*log (R i)-R i+1)+a i*(R i-1-log (R i)))) ∧
          Jloss x≤Jloss q ∧ (Jloss q=Jloss x ↔ q=x) := by
  classical
  intro a L ok Jloss
  have pa i : 0<a i := sum_pos (fun j _ => mul_pos (pw j) (pp j i)) univ_nonempty
  have sa : (∑ i,a i)=1 := by dsimp only [a]; rw [sum_comm]; simp_rw [←mul_sum,sp,mul_one,sw]
  choose X ct inc prop using fun i => inverseLogShift (a i) (pa i)
  let S := fun c => ∑ i,X i (L i+c)
  have si : StrictMono S := by
    intro c d cd; exact sum_lt_sum_of_nonempty univ_nonempty
      (fun i _ => inc i (by linarith : L i+c<L i+d))
  have cont : Continuous S := continuous_finsetSum _ (fun i _ => (ct i).comp (by fun_prop))
  have uniq i u v (pu : 0<u) (pv : 0<v) (e : log u-a i/u=log v-a i/v) : u=v := by
    have mono : StrictMonoOn (fun x => log x-a i/x) (Ioi 0) := by
      intro x hx y hy xy; linarith only [log_lt_log hx xy,div_lt_div_of_pos_left (pa i) hx xy]
    exact mono.injOn pu pv e
  let k := fun i => log (a i)-1-L i
  have anchor i : X i (L i+k i)=a i := by
    have z := prop i (L i+k i); apply uniq i _ _ z.1 (pa i); rw [div_self (pa i).ne',z.2]
    dsimp [k]; ring
  obtain ⟨l,_,low⟩ := exists_min_image univ k univ_nonempty
  obtain ⟨h,_,hi⟩ := exists_max_image univ k univ_nonempty
  have lb : S (k l)≤1 := by
    rw [←sa]; apply sum_le_sum; intro i _; rw [←anchor i]
    exact (inc i).monotone (add_le_add_right (low _ (mem_univ _)) _)
  have ub : 1≤S (k h) := by
    rw [←sa]; apply sum_le_sum; intro i _; rw [←anchor i]
    exact (inc i).monotone (add_le_add_right (hi _ (mem_univ _)) _)
  obtain ⟨c,_,norm⟩ := intermediate_value_Icc (hi l (mem_univ _)) cont.continuousOn ⟨lb,ub⟩
  let x := fun i => X i (L i+c); have px i : 0<x i := (prop i _).1
  have eq i : log (x i)-a i/x i=L i+c := (prop i _).2
  refine ⟨c,x,⟨px,norm⟩,eq,?_,?_⟩
  · intro k y hy v; have e : y=fun i => X i (L i+k) := funext fun i =>
      uniq i _ _ (hy.1 i) (prop i _).1 ((v i).trans (prop i _).2.symm)
    have sk : S k=1 := by
      dsimp only [S]; rw [←hy.2]
      exact sum_congr rfl fun i _ => (congrFun e i).symm
    have kc := si.injective (sk.trans norm.symm); exact ⟨kc,by simpa only [kc] using e⟩
  · intro q hq R
    let F := fun i z => (z-a i)*log z-z*L i
    have form y : Jloss y=(∑ i,∑ j,w j*(p j i*log (p j i)))+∑ i,F i (y i) := by
      dsimp only [Jloss]; simp_rw [mul_sum]; rw [sum_comm,←sum_add_distrib]
      apply sum_congr rfl; intro i _
      have cell j : w j*((p j i-y i)*(log (p j i)-log (y i)))=w j*(p j i*log (p j i))-
          (w j*p j i)*log (y i)+w j*(y i*log (y i))-(w j*log (p j i))*y i := by ring
      simp_rw [cell,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,←sum_mul,sw,one_mul]
      dsimp only [a,L,F]; ring
    let gap := fun i => x i*(R i*log (R i)-R i+1)+a i*(R i-1-log (R i))
    have ratio i : R i*x i=q i := div_mul_cancel₀ _ (px i).ne'
    have term i : F i (q i)-F i (x i)=gap i+(1+c)*(q i-x i) := by
      have v := eq i; dsimp only [F,gap,R]; rw [log_div (hq.1 i).ne' (px i).ne'];
      field_simp [(px i).ne'] at v ⊢; linear_combination (q i-x i)*v
    have total : Jloss q-Jloss x=∑ i,gap i := by
      rw [form,form,add_sub_add_left_eq_sub,←sum_sub_distrib]
      simp_rw [term,sum_add_distrib,←mul_sum,
        sum_sub_distrib,hq.2,show (∑ i,x i)=1 from norm,sub_self,mul_zero,add_zero]
    have pr i : 0<R i := div_pos (hq.1 i) (px i)
    have one i : 0≤R i*log (R i)-R i+1 := by
      have v := negMulLog_le_one_sub_self (pr i).le; rw [negMulLog_def] at v; linarith only [v]
    have two i : 0≤R i-1-log (R i) := sub_nonneg.mpr (log_le_sub_one_of_pos (pr i))
    have nn i : 0≤gap i := add_nonneg (mul_nonneg (px i).le (one i)) (mul_nonneg (pa i).le (two i))
    refine ⟨total,sub_nonneg.mp (total ▸ sum_nonneg fun i _ => nn i),⟨fun v => ?_,fun e => e ▸ rfl⟩⟩
    rw [v,sub_self] at total; funext i; by_contra ne
    have nr : R i≠1 := by intro u; have z := ratio i; rw [u,one_mul] at z; exact ne z.symm
    have g := mul_pos (pa i) (sub_pos.mpr (log_lt_sub_one_of_pos (pr i) nr))
    have pos : 0<gap i := add_pos_of_nonneg_of_pos (mul_nonneg (px i).le (one i)) g
    exact pos.ne' ((sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp total.symm i (mem_univ i))

end MathlibExt.Probability
