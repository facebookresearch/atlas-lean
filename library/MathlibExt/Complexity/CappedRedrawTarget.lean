/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Exact capped rejection sampling with a compulsory final proposal.**
Take finite proposal and target weights $p,q$, each totaling one, with all $p_i>0$.
For $k\ge2$, draw up to $k+1$ iid proposals from $p$ sequentially, drawing each only if
reached and stopping at the first acceptance. At each reached early stage, conditionally
on its label $i$ and the past, accept with probability $h_i$ using fresh independent
randomness. On exhaustion return the independent last draw. Let $M=\max_i q_i/p_i$
lie strictly between one and $k+1$, and put $m=\min_i q_i/p_i$. There is a unique
$s\in(0,1)$ with $1+s+\cdots+s^k=M$. Exact simulation is possible precisely when
$s^k\le m$. In that case the least expected number of proposals is $M$, and the
unique rule attaining it accepts label $i$ with probability
$(q_i/p_i-s^k)/(1+\cdots+s^{k-1})$ on every early draw.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, considers finite positive sampling laws and iid
coordinates. Exact simulation using a bounded number of proposals with a compulsory final draw
is proved here. -/
theorem capped_redraw_target {I : Type*} [Fintype I] (p q : I → ℝ) (pp : ∀ i, 0 < p i)
    (sp : (∑ i, p i) = 1) (sq : (∑ i, q i) = 1) (k : ℕ) (pk : 2 ≤ k)
    (lo hi : I) (low : ∀ i, q lo / p lo ≤ q i / p i) (high : ∀ i, q i / p i ≤ q hi / p hi) :
    let R := fun i => q i/p i
    let T := fun s : ℝ => ∑ j∈range k,s^j
    let G := fun s : ℝ => ∑ j∈range (k+1),s^j
    let S := fun h : I → ℝ => ∑ i,p i*(1-h i)
    let fit := fun h : I → ℝ => (∀ i,h i∈Set.Icc (0:ℝ) 1) ∧
      ∀ i,p i*(T (S h)*h i+(S h)^k)=q i
    1<R hi → R hi<(k+1:ℝ) → ∃ s,s∈Set.Ioo (0:ℝ) 1 ∧ G s=R hi ∧
      (∀ t≥0,G t=R hi ↔ t=s) ∧ ((∃ h,fit h) ↔ s^k≤R lo) ∧ (s^k≤R lo →
        let h := fun i => (R i-s^k)/T s
        fit h ∧ ∀ g,fit g → R hi≤G (S g) ∧ (G (S g)=R hi ↔ g=h)) := by
  classical
  intro R T G S fit l u
  have scale i : p i*R i=q i := by dsimp only [R]; field_simp [(pp i).ne']
  have add t : G t=T t+t^k := sum_range_succ ..
  have positive t (nt : 0≤t) : 0<T t := by
    apply sum_pos' (fun j _ => pow_nonneg nt _); exact ⟨0,mem_range.mpr (show 0<k by omega),by simp⟩
  have inc : StrictMonoOn G (Set.Ici 0) := by
    intro a ha b _ lt; apply sum_lt_sum (fun j _ => pow_le_pow_left₀ ha lt.le _)
    exact ⟨1,mem_range.mpr (by omega),by simpa using lt⟩
  have one : G 1=k+1 := by simp [G]
  have zero : G 0=1 := by simp [G]
  have cont : Continuous G := by dsimp only [G]; fun_prop
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc zero_le_one cont.continuousOn
    (show R hi∈Set.Icc (G 0) (G 1) from ⟨zero.trans_le l.le,u.le.trans_eq one.symm⟩)
  have ps : 0<s := hs.1.lt_of_ne (by intro e; rw [←e,zero] at eq; linarith only [eq,l])
  have su : s<1 := hs.2.lt_of_ne (by intro e; rw [e,one] at eq; linarith only [eq,u])
  have tp := positive s ps.le
  have bounds h (ok : fit h) : 0≤S h ∧ s≤S h ∧ (S h)^k≤R lo := by
    have nt : 0≤S h := sum_nonneg (fun i _ => mul_nonneg (pp i).le (sub_nonneg.mpr (ok.1 i).2))
    have val i : T (S h)*h i+(S h)^k=R i :=
      mul_left_cancel₀ (pp i).ne' ((ok.2 i).trans (scale i).symm)
    have ceiling : R hi≤G (S h) := by
      rw [←val,add]; gcongr; exact mul_le_of_le_one_right (positive _ nt).le (ok.1 hi).2
    have floor : (S h)^k≤R lo := by
      rw [←val]; linarith only [mul_nonneg (positive _ nt).le (ok.1 lo).1]
    exact ⟨nt,le_of_not_gt (fun g => (inc nt ps.le g).not_ge (eq.trans_le ceiling)),floor⟩
  let h := fun i => (R i-s^k)/T s
  have fits (floor : s^k≤R lo) : fit h := by
    have cell i : h i*T s=R i-s^k := div_mul_cancel₀ _ tp.ne'
    have check i : h i∈Set.Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr (floor.trans (low i))) tp.le,(div_le_one tp).mpr ?_⟩
      have e := high i; linarith only [e,eq,add s]
    have total : S h=s := by
      have z i : p i*(1-h i)*T s=p i*T s-q i+p i*s^k := by
        linear_combination -(p i)*(cell i) - (scale i)
      apply mul_right_cancel₀ tp.ne'; dsimp only [S]; rw [sum_mul]; simp_rw [z]
      rw [sum_add_distrib,sum_sub_distrib,←sum_mul,←sum_mul,sp,sq];
      linarith only [geom_sum_mul_neg s k]
    refine ⟨check,fun i => ?_⟩; rw [total]; have z := cell i
    calc p i*(T s*h i+s^k)=p i*R i := by congr 1; linarith only [z]
         _=q i := scale i
  refine ⟨s,⟨ps,su⟩,eq,fun t ht => ⟨fun e => inc.injOn ht ps.le (e.trans eq.symm),fun e => e ▸ eq⟩,
    ⟨fun ⟨g,ok⟩ => (pow_le_pow_left₀ ps.le (bounds g ok).2.1 k).trans (bounds g ok).2.2,
      fun f => ⟨h,fits f⟩⟩,?_⟩
  intro floor; refine ⟨fits floor,?_⟩; intro g ok; obtain ⟨nt,sg,_⟩ := bounds g ok
  have le := inc.monotoneOn ps.le nt sg; rw [eq] at le; refine ⟨le,⟨?_,?_⟩⟩
  · intro e; have same := inc.injOn nt ps.le (e.trans eq.symm); funext i
    apply (eq_div_iff tp.ne').mpr
    have z := mul_left_cancel₀ (pp i).ne' ((ok.2 i).trans (scale i).symm); rw [same] at z
    linarith only [z]
  · intro e; subst g; have z := (fits floor).2 hi; have highOne : h hi=1 := by
      dsimp only [h]; rw [←eq,add,add_sub_cancel_right,div_self tp.ne']
    rw [highOne,mul_one,←add] at z; exact mul_left_cancel₀ (pp hi).ne' (z.trans (scale hi).symm)

end MathlibExt.Probability
