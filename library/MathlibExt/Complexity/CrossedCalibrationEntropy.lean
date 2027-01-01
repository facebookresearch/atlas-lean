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
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set Real
open scoped BigOperators

private theorem columnPath (a b t : ℝ) (pa : 0 < a) (pb : 0 < b) (pt : 0 < t) (tu : t < a + b) :
    let l := max 0 (t-b); let h := min a t
    ∃ X : ℝ → ℝ,Continuous X ∧ X 0=l ∧ X 1=h ∧ ∀ z∈Set.Ioo (0:ℝ) 1,
      X z∈Set.Ioo l h ∧ (1-z)*(X z*(b-t+X z))=z*((a-X z)*(t-X z)) := by
  intro l h
  have lh : l<h := max_lt_iff.mpr ⟨lt_min pa pt,lt_min (by linarith) (by linarith)⟩
  let P := fun x : ℝ => x*(b-t+x); let Q := fun x : ℝ => (a-x)*(t-x)
  let F := fun x => P x/(P x+Q x)
  have bnds x (v : x∈Set.Icc l h) : 0≤x ∧ 0≤b-t+x ∧ 0≤a-x ∧ 0≤t-x := by
    obtain ⟨v,w⟩ := v; obtain ⟨u,k⟩ := max_le_iff.mp v; obtain ⟨s,r⟩ := le_min_iff.mp w
    exact ⟨u,by linarith,by linarith,by linarith⟩
  have lower x (v : l<x) : 0<P x := by
    obtain ⟨c,d⟩ := max_lt_iff.mp v; exact mul_pos c (by linarith)
  have upper x (v : x<h) : 0<Q x := by
    obtain ⟨c,d⟩ := lt_min_iff.mp v; exact mul_pos (by linarith) (by linarith)
  have pos x (v : x∈Set.Icc l h) : 0<P x+Q x := by
    obtain ⟨u,y,s,r⟩ := bnds _ v; rcases eq_or_lt_of_le v.1 with e|e
    · exact add_pos_of_nonneg_of_pos (mul_nonneg u y) (upper _ (e ▸ lh))
    · exact add_pos_of_pos_of_nonneg (lower _ e) (mul_nonneg s r)
  have fl : F l=0 := by dsimp only [F,P,l]; rw [max_def]; split_ifs <;> ring_nf
  have fh : F h=1 := by
    have q : Q h=0 := by dsimp only [Q,h]; rw [min_def]; split_ifs <;> ring
    dsimp only [F]; rw [q,add_zero,div_self (lower _ lh).ne']
  have inc : StrictMonoOn F (Set.Icc l h) := by
    intro x hx y hy xy; obtain ⟨p1,p2,p3,p4⟩ := bnds x hx; obtain ⟨q1,q2,q3,q4⟩ := bnds y hy
    have py := lower y (hx.1.trans_lt xy); have qx := upper x (xy.trans_le hy.2)
    have lp : P x<P y := by
      dsimp only [P]; have sy : 0<b-t+x+y := by linarith only [xy,p1,p2]
      nlinarith only [mul_pos (sub_pos.mpr xy) sy]
    have lq : Q y≤Q x := mul_le_mul (by linarith) (by linarith) q4 p3
    apply (div_lt_div_iff₀ (pos x hx) (pos y hy)).mpr; linarith only [mul_lt_mul_of_pos_right lp qx,
      mul_le_mul_of_nonneg_left lq (mul_nonneg p1 p2)]
  have ct : ContinuousOn F (Set.Icc l h) := by
    apply ContinuousOn.div (by dsimp [P]; fun_prop)
    · dsimp [P,Q]; fun_prop
    · exact fun x hx => (pos _ hx).ne'
  let D := Set.Icc l h; let U := Set.Icc (0:ℝ) 1
  have box x (hx : x∈D) : F x∈U := by
    change F x∈Set.Icc (0:ℝ) 1; rw [←fl,←fh]
    exact ⟨inc.monotoneOn ⟨le_rfl,lh.le⟩ hx hx.1,inc.monotoneOn hx ⟨lh.le,le_rfl⟩ hx.2⟩
  let f : D → U := fun x => ⟨F x,box x x.2⟩
  have fs : StrictMono f := fun x y xy => inc x.2 y.2 xy
  have sur : Function.Surjective f := by
    intro z; obtain ⟨x,hx,eq⟩ := intermediate_value_Icc lh.le ct (show (z:ℝ)∈Set.Icc (F l) (F h) by
      rw [fl,fh]; exact z.2); exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  let E : D ≃o U := StrictMono.orderIsoOfRightInverse f fs (fun u => (sur u).choose)
    (fun u => (sur u).choose_spec)
  let X := fun z => ((E.symm (Set.projIcc 0 1 zero_le_one z)):ℝ)
  have val z (hz : z∈U) : F (X z)=z := by
    have v := congrArg Subtype.val (E.apply_symm_apply (Set.projIcc 0 1 zero_le_one z))
    change F (X z)=_ at v; simpa only [Set.projIcc_of_mem _ hz] using v
  have inside z : X z∈D := (E.symm _).2
  refine ⟨X,continuous_subtype_val.comp (E.symm.continuous.comp continuous_projIcc),
    inc.injOn (inside 0) ⟨le_rfl,lh.le⟩ ((val 0 ⟨le_rfl,zero_le_one⟩).trans fl.symm),
    inc.injOn (inside 1) ⟨lh.le,le_rfl⟩ ((val 1 ⟨zero_le_one,le_rfl⟩).trans fh.symm),?_⟩
  intro z hz; have eq := val z ⟨hz.1.le,hz.2.le⟩
  have bnd := inside z
  refine ⟨⟨bnd.1.lt_of_ne (by intro v; rw [←v,fl] at eq; linarith only [eq,hz.1]),
    bnd.2.lt_of_ne (by intro v; rw [v,fh] at eq; linarith only [eq,hz.2])⟩,?_⟩
  have balance := (div_eq_iff (pos _ bnd).ne').mp eq; dsimp only [P,Q] at balance
  linarith only [balance]

private theorem tangentEntropy (x m : ℝ) (hx : 0 ≤ x) (hm : 0 < m) :
    negMulLog x≤negMulLog m+(-log m-1)*(x-m) ∧
    (negMulLog x=negMulLog m+(-log m-1)*(x-m) ↔ x=m) := by
  have e := negMulLog_mul m (x/m); rw [mul_div_cancel₀ _ hm.ne'] at e
  have gap : negMulLog m+(-log m-1)*(x-m)-negMulLog x=m*(1-x/m-negMulLog (x/m)) := by
    rw [e]; rw [negMulLog_def] at *; field_simp [hm.ne']; ring
  have v := negMulLog_le_one_sub_self (div_nonneg hx hm.le)
  refine ⟨sub_nonneg.mp (gap ▸ mul_nonneg hm.le (sub_nonneg.mpr v)),⟨?_,?_⟩⟩
  · intro hit; by_contra ne; have z := negMulLog_lt_one_sub_self (div_nonneg hx hm.le)
      (fun h => ne ((div_eq_one_iff_eq hm.ne').mp h))
    have gt := mul_pos hm (sub_pos.mpr z); linarith only [hit,gap,gt]
  · rintro rfl; ring

/-- **Unique maximum-entropy truth table under crossed binary forecast margins.**
Column $i$ has strictly positive masses $a_i,b_i$ in two forecast rows and truth mass $t_i$
strictly between zero and $a_i+b_i$. Fix the first-row truth total strictly between the sums
of the columnwise feasibility endpoints. Among calibrated completions, exactly one maximizes
conditional binary entropy. Every cell is interior there, and all columns have the same
first-row to second-row posterior odds ratio. Entropy below omits constants fixed by the
observed bin sizes; the criterion compares all feasible tables, including boundary ones.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.22, pp. 319–320, introduces the convex integrand x log x,
with value zero at zero, and asks about its entropy functional. Conditional entropy maximization
with both row and column calibration constraints is proved here. -/
theorem crossed_calibration_entropy {I : Type*} [Fintype I] (a b t : I → ℝ) (A : ℝ)
    (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) (pt : ∀ i, 0 < t i) (cap : ∀ i, t i < a i + b i)
    (low : (∑ i, max 0 (t i - b i)) < A) (high : A < ∑ i, min (a i) (t i)) :
    let l := fun i => max 0 (t i-b i); let h := fun i => min (a i) (t i)
    let ok := fun (y : I → ℝ) => (∑ i,y i)=A ∧ ∀ i,y i∈Set.Icc (l i) (h i)
    let H := fun y : I → ℝ => ∑ i,(negMulLog (y i)+negMulLog (a i-y i)+
      negMulLog (t i-y i)+negMulLog (b i-t i+y i))
    ∃ x,ok x ∧ (∀ i,x i∈Set.Ioo (l i) (h i)) ∧ (∃ r>0,∀ i,
      x i*(b i-t i+x i)=r*((a i-x i)*(t i-x i))) ∧ ∀ y,ok y → H y≤H x ∧ (H y=H x ↔ y=x) := by
  classical
  intro l h ok H
  choose X cont x0 x1 interior using fun i =>
    columnPath (a i) (b i) (t i) (pa i) (pb i) (pt i) (cap i)
  let F := fun s => ∑ i,X i s; have ct : Continuous F := continuous_finsetSum _ (fun i _ => cont i)
  have f0 : F 0<A := by dsimp only [F]; simp_rw [x0]; exact low
  have f1 : A<F 1 := by dsimp only [F]; simp_rw [x1]; exact high
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc zero_le_one ct.continuousOn ⟨f0.le,f1.le⟩
  have ps := hs.1.lt_of_ne (by rintro rfl; linarith only [f0,eq])
  have us := hs.2.lt_of_ne (by rintro rfl; linarith only [f1,eq])
  let x := fun i => X i s; have xi i : x i∈Set.Ioo (l i) (h i) := (interior i s ⟨ps,us⟩).1
  let r := s/(1-s); have pr : 0<r := div_pos ps (sub_pos.mpr us)
  have balance i : x i*(b i-t i+x i)=r*((a i-x i)*(t i-x i)) := by
    have v := (interior i s ⟨ps,us⟩).2; dsimp only [r,x]; field_simp [(sub_pos.mpr us).ne']
    linarith only [v]
  refine ⟨x,⟨eq,fun i => ⟨(xi i).1.le,(xi i).2.le⟩⟩,xi,⟨r,pr,balance⟩,?_⟩
  intro y hy
  let cell := fun i (v : ℝ) => negMulLog v+negMulLog (a i-v)+negMulLog (t i-v)+negMulLog (b i-t i+v)
  have cmp i : cell i (y i)≤cell i (x i)-log r*(y i-x i) ∧
      (cell i (y i)=cell i (x i)-log r*(y i-x i) → y i=x i) := by
    obtain ⟨u,v⟩ := xi i; obtain ⟨p1,p2⟩ := max_lt_iff.mp u; obtain ⟨p3,p4⟩ := lt_min_iff.mp v
    obtain ⟨c,d⟩ := hy.2 i; obtain ⟨c1,c2⟩ := max_le_iff.mp c; obtain ⟨c3,c4⟩ := le_min_iff.mp d
    have n2 : 0<b i-t i+x i := by linarith only [p2]
    have lg := congrArg log (balance i); rw [log_mul p1.ne' n2.ne',log_mul pr.ne' (mul_pos
      (sub_pos.mpr p3) (sub_pos.mpr p4)).ne',
      log_mul (sub_pos.mpr p3).ne' (sub_pos.mpr p4).ne'] at lg
    have s1 := tangentEntropy _ _ c1 p1
    have s2 := tangentEntropy _ _ (sub_nonneg.mpr c3) (sub_pos.mpr p3)
    have s3 := tangentEntropy _ _ (sub_nonneg.mpr c4) (sub_pos.mpr p4)
    have s4 := tangentEntropy (b i-t i+y i) _ (by linarith only [c2]) n2
    have slopes := congrArg (fun u : ℝ => u*(y i-x i)) lg
    dsimp only [cell]; refine ⟨by linarith only [slopes,s1.1,s2.1,s3.1,s4.1],fun e => s1.2.mp ?_⟩
    linarith only [slopes,e,s1.1,s2.1,s3.1,s4.1]
  have resume : (∑ i,(cell i (x i)-log r*(y i-x i)))=H x := by
    simp_rw [sum_sub_distrib,←mul_sum,sum_sub_distrib,hy.1,show (∑ i,x i)=A from eq,sub_self,
      mul_zero,sub_zero]; rfl
  refine ⟨(sum_le_sum (fun i _ => (cmp i).1)).trans_eq resume,⟨fun v => ?_,fun v => v ▸ rfl⟩⟩
  funext i; apply (cmp i).2
  exact (sum_eq_sum_iff_of_le (fun i _ => (cmp i).1)).mp (v.trans resume.symm) i (mem_univ i)

end MathlibExt.Probability
