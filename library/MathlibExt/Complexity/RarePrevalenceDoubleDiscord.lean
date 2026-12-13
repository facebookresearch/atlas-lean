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
open Finset Real Set
open scoped BigOperators

/-- **Rare prevalence forces a stricter upper bound for two discordant pairs.**
Draw a hidden Bernoulli propensity from a finitely supported distribution. Conditional
on this same draw, the four bits are independent and identically distributed Bernoulli
variables with that propensity. Write $m$ for the
prevalence and $r$ for the average conditional variance. The probability that each
of two disjoint pairs disagrees is four times the second moment of that variance.
For $m/2<r<m(1-m)$ and $m<1/2$, the largest second moment of the conditional variance
among these finitely supported distributions is strictly below $r/4$.
The maximizing propensities are zero and $1-r/m$, and this two-point support is
necessary for equality.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, treats finite product sampling. The sharp bound
for repeated conditional disagreement at fixed prevalence is proved here. -/
theorem rare_prevalence_double_discord (m r : ℝ) (rare : m ∈ Ioo (0 : ℝ) (1 / 2))
    (high : m / 2 < r) (interior : r < m * (1 - m)) :
    let G := fun x : ℝ => x*(1-x); let q := 1-r/m; let U := r*G q
    let fit := fun (I : Type) [Fintype I] (p x : I → ℝ) => (∀ i,0≤p i ∧ x i∈Icc (0:ℝ) 1) ∧
      (∑ i,p i)=1 ∧ (∑ i,p i*x i)=m ∧ (∑ i,p i*G (x i))=r
    let H := fun {I : Type} [Fintype I] (p x : I → ℝ) => ∑ i,p i*(G (x i))^2
    U<r/4 ∧ (∃ p x : Fin 2 → ℝ,fit _ p x ∧ H p x=U) ∧
      ∀ {I : Type} [Fintype I] (p x : I → ℝ),fit _ p x → H p x≤U ∧
        (H p x=U ↔ ∀ i,0<p i → x i=0 ∨ x i=q) := by
  intro G q U fit H; have pm := rare.1
  have pr : 0<r := by linarith only [pm,high]
  have id : m*(1-q)=r := by dsimp only [q]; field_simp; ring
  have qm : m<q := by
    dsimp only [q]
    have h : r/m<1-m := (div_lt_iff₀ pm).mpr (by linarith only [interior]); linarith only [h]
  have qh : q<1/2 := by
    dsimp only [q]; have h : 1/2<r/m := (lt_div_iff₀ pm).mpr (by linarith only [high]); linarith
  have pq := pm.trans qm
  let u := m/q; have pu : u∈Ioo (0:ℝ) 1 := ⟨div_pos pm pq,(div_lt_one pq).mpr qm⟩
  have uq : u*q=m := div_mul_cancel₀ _ pq.ne'
  refine ⟨?_,⟨![1-u,u],![0,q],?_,?_⟩,?_⟩
  · dsimp only [U,G]
    nlinarith only [mul_pos pr (sq_pos_of_pos (show 0<1/2-q by linarith only [qh]))]
  · refine ⟨?_,?_,?_,?_⟩
    · intro i
      fin_cases i <;> dsimp <;> refine ⟨?_,?_,?_⟩ <;> linarith [pu.1,pu.2]
    · rw [Fin.sum_univ_two]; dsimp; ring
    · rw [Fin.sum_univ_two]; dsimp; linear_combination uq
    · rw [Fin.sum_univ_two]; dsimp [G]; linear_combination (1-q)*uq+id
  · rw [show H ![1-u,u] ![0,q]=u*(G q)^2 by simp [H,G,Fin.sum_univ_two]]
    dsimp only [U,G]; linear_combination q*(1-q)^2*uq+q*(1-q)*id
  · intro I _ p x F; obtain ⟨box,unit,mu,var⟩ := F
    let gap := fun t : ℝ => t*(t-q)^2*(2-2*q-t)
    have gp i : 0≤gap (x i) := mul_nonneg (mul_nonneg (box i).2.1 (sq_nonneg _))
        (by linarith only [qh,(box i).2.2])
    have cert t : gap t+(G t)^2=(2-2*q)*q^2*t+(1-4*q+3*q^2)*(t-G t) := by dsimp [gap,G]; ring
    have eq i : p i*gap (x i)=(2-2*q)*q^2*(p i*x i)+(1-4*q+3*q^2)*(p i*x i-p i*G (x i))-p i*(G
        (x i))^2 := by
      linear_combination p i*(cert (x i))
    have upper : ∑ i,p i*gap (x i)=U-H p x := by
      simp_rw [eq,mul_sub]
      rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,mu,var]
      dsimp only [U,G,H]; linear_combination (1-3*q+2*q^2)*id
    have nn (f : I→ℝ) (hf : ∀ i,0≤f i) : 0≤∑ i,p i*f i := sum_nonneg fun i _ => mul_nonneg
        (box i).1 (hf i)
    have sat (f : I→ℝ) (hf : ∀ i,0≤f i) : (∑ i,p i*f i)=0 ↔ ∀ i,0<p i → f i=0 := by
      constructor
      · intro h i pi
        have le := single_le_sum (f := fun j => p j*f j) (fun j _ => mul_nonneg (box j).1
            (hf j)) (mem_univ i)
        rw [h] at le; exact le_antisymm (nonpos_of_mul_nonpos_right le pi) (hf i)
      · intro h; apply sum_eq_zero; intro i _; rcases (box i).1.eq_or_lt with e|e
        · rw [←e,zero_mul]
        · rw [h i e,mul_zero]
    refine ⟨by linarith only [upper,nn _ gp],?_⟩
    · rw [eq_comm,←sub_eq_zero,←upper,sat _ gp]
      apply forall_congr'; intro i; apply forall_congr'; intro _
      dsimp only [gap]
      simp [mul_eq_zero,sub_eq_zero,(show 2-2*q-x i≠0 by linarith only [qh,(box i).2.2])]


end MathlibExt.Probability
