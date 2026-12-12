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
open Finset Set
open scoped BigOperators

/-- **Minimax linear fusion discards readings above an endogenous bias cutoff.** Combine a finite
nonempty family of readings of one quantity with weights summing to one. Their errors about the
biases are centred and uncorrelated with positive variance $v_i$, and the unknown individual biases
lie in $[-b_i,b_i]$ with $b_i\ge0$. Weights may be signed. The worst squared bias adds to the noise
variance. The equation $t=\sum_i b_i(1-b_it)_+/v_i$ has one nonnegative solution. The unique optimal
weights are proportional to $(1-b_it)_+/v_i$; the minimum worst-case mean squared error is the
reciprocal of their unnormalized sum. If every bias bound vanishes this gives the ordinary
inverse-variance weights.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks for identities involving the centered second
moment and notes their real-valued scope. The minimax combination with coordinatewise bias
bounds is proved here. -/
theorem bounded_bias_linear_fusion {I : Type*} [Fintype I] [Nonempty I] (b v : I → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hv : ∀ i, 0 < v i) :
    let a := fun t i => max (1-b i*t) 0/v i
    let F := fun t => ∑ i,b i*a t i
    let risk := fun (w e : I → ℝ) => (∑ i,v i*(w i)^2)+(∑ i,w i*e i)^2
    let worst := fun (w : I → ℝ) => (∑ i,v i*(w i)^2)+(∑ i,b i*|w i|)^2
    (∀ w,IsGreatest {z | ∃ e : I → ℝ,(∀ i,|e i|≤b i) ∧ risk w e=z} (worst w)) ∧
      ∃ t,0≤t ∧ F t=t ∧ (∀ s,F s=s → s=t) ∧
        let Z := ∑ i,a t i; let u := fun i => a t i/Z
        0<Z ∧ (∑ i,u i)=1 ∧ worst u=1/Z ∧ ∀ w,(∑ i,w i)=1 →
          worst u+(∑ i,v i*(w i-u i)^2)≤worst w ∧ (worst w=worst u ↔ w=u) := by
  classical
  intro a F risk worst
  constructor
  · intro w; let e := fun i => if 0≤w i then b i else -b i
    have term i : w i*e i=b i*|w i| := by
      dsimp only [e]; split_ifs with h
      · rw [abs_of_nonneg h,mul_comm]
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    refine ⟨⟨e,fun i => by dsimp only [e]; split <;> simp [abs_of_nonneg (hb i)],
      by dsimp [risk,worst]; simp_rw [term]⟩,?_⟩
    rintro _ ⟨f,ok,rfl⟩; apply add_le_add_right
    have l : |∑ i,w i*f i|≤∑ i,b i*|w i| := calc
      _ ≤ ∑ i,|w i*f i| := abs_sum_le_sum_abs ..
      _ ≤ _ := sum_le_sum fun i _ => by rw [abs_mul,mul_comm]; gcongr; exact ok i
    exact sq_le_sq' (by linarith only [(abs_le.mp l).1]) (abs_le.mp l).2
  · have mono : Antitone F := by
      intro x y le; apply sum_le_sum; intro i _; dsimp only [a]
      gcongr <;> first | exact hb _ | exact (hv _).le
    have nn t i : 0≤a t i := div_nonneg (le_max_right ..) (hv i).le
    have fpos : 0≤F 0 := sum_nonneg fun i _ => mul_nonneg (hb i) (nn 0 i)
    have cont : Continuous (fun t => F t-t) := by dsimp only [F,a]; fun_prop
    obtain ⟨t,bt,eq⟩ := intermediate_value_Icc' fpos cont.continuousOn
      (show (0:ℝ)∈Icc (F (F 0)-F 0) (F 0-0) from ⟨sub_nonpos.mpr (mono fpos),by simpa⟩)
    have root := sub_eq_zero.mp eq
    have uniq s (hs : F s=s) : s=t := by
      rcases lt_trichotomy s t with h|e|h
      · exact False.elim (h.not_ge (root ▸ hs ▸ mono h.le))
      · exact e
      · exact False.elim (h.not_ge (hs ▸ root ▸ mono h.le))
    refine ⟨t,bt.1,root,uniq,?_⟩; intro Z u
    have pos : 0<Z := by
      by_contra! l; have z : (∑ i,a t i)=0 := le_antisymm l (sum_nonneg fun i _ => nn t i)
      have zero i := (sum_eq_zero_iff_of_nonneg (fun i _ => nn t i)).mp z i (mem_univ _)
      have zeroT : t=0 := by rw [←root]; dsimp only [F]; simp_rw [zero,mul_zero,sum_const_zero]
      let j := Classical.arbitrary I; have h := zero j; rw [zeroT] at h; simp [a,(hv j).ne'] at h
    have total : (∑ i,u i)=1 := by dsimp only [u]; rw [←sum_div,div_self pos.ne']
    have good i : 0≤u i := div_nonneg (nn t i) pos.le
    let B := fun (w : I → ℝ) => ∑ i,b i*|w i|
    have unit : B u=t/Z := by
      dsimp only [B]; simp_rw [abs_of_nonneg (good _)]; dsimp only [u]
      simp_rw [←mul_div_assoc,←sum_div]; change F t/Z=t/Z; rw [root]
    have coord i : v i*u i+B u*b i≥1/Z := by
      rw [unit]; dsimp only [u,a]; have e := le_max_left (1-b i*t) 0
      rw [←mul_div_assoc,show v i*(max (1-b i*t) 0/v i)=max (1-b i*t) 0 by field_simp [(hv i).ne'],
        div_mul_eq_mul_div,←add_div]
      exact div_le_div_of_nonneg_right (by linarith only [e]) pos.le
    have active i : (v i*u i+B u*b i)*u i=(1/Z)*u i := by
      by_cases h : 1-b i*t≤0
      · have z : u i=0 := by simp [u,a,max_eq_right h]
        rw [z,mul_zero,mul_zero]
      · rw [unit]; dsimp only [u,a]; rw [max_eq_left (le_of_not_ge h)]
        field_simp [(hv i).ne',pos.ne']; ring
    have minval : worst u=1/Z := by
      have e := sum_congr (s₁ := Finset.univ) rfl (fun i _ => active i)
      simp_rw [add_mul,mul_assoc,sum_add_distrib,←mul_sum,total,mul_one] at e
      change (∑ i,v i*(u i)^2)+(B u)^2=1/Z
      have bval : (∑ i,b i*u i)=B u := by simp [B,abs_of_nonneg (good _)]
      simpa only [bval,pow_two] using e
    refine ⟨pos,total,minval,?_⟩; intro w hw
    have cert i : (1/Z)*w i ≤ v i*u i*w i+B u*(b i*|w i|) := by
      rcases le_or_gt 0 (w i) with h|h
      · rw [abs_of_nonneg h]; nlinarith only [mul_le_mul_of_nonneg_right (coord i) h]
      · by_cases l : 1-b i*t≤0
        · have z : u i=0 := by simp [u,a,max_eq_right l]
          rw [z,mul_zero,zero_mul,zero_add,unit]
          exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le).trans
            (mul_nonneg (div_nonneg bt.1 pos.le) (mul_nonneg (hb i) (abs_nonneg _)))
        · have same : v i*u i+B u*b i=1/Z := by
            rw [unit]; dsimp only [u,a]; rw [max_eq_left (le_of_not_ge l)]
            field_simp [(hv i).ne',pos.ne']; ring
          rw [←same,add_mul,mul_assoc]; apply add_le_add_right; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_abs_self _) (hb i)) (unit ▸ div_nonneg bt.1 pos.le)
    have sum := sum_le_sum (s := univ) fun i _ => cert i
    simp_rw [←mul_sum,hw,mul_one,sum_add_distrib,←mul_sum] at sum
    have expand : (∑ i,v i*(w i-u i)^2)=(∑ i,v i*(w i)^2)+(∑ i,v i*(u i)^2)-
        2*(∑ i,v i*u i*w i) := by
      simp_rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
    change 1/Z≤(∑ i,v i*u i*w i)+B u*B w at sum
    have id : (∑ i,v i*(u i)^2)+(B u)^2=1/Z := minval
    have lb : worst u+(∑ i,v i*(w i-u i)^2)≤worst w := by
      rw [minval,expand]; change _≤(∑ i,v i*(w i)^2)+(B w)^2
      nlinarith only [sum,id,sq_nonneg (B w-B u)]
    refine ⟨lb,⟨?_,fun e => e ▸ rfl⟩⟩; intro eq; rw [eq] at lb
    have nneg (i : I) (_ : i∈Finset.univ) := mul_nonneg (hv i).le (sq_nonneg (w i-u i))
    have z := le_antisymm (show (∑ i,v i*(w i-u i)^2)≤0 by linarith only [lb]) (sum_nonneg nneg)
    funext i; have cell := (sum_eq_zero_iff_of_nonneg nneg).mp z i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp cell).resolve_left (hv i).ne'))

end MathlibExt.Probability
