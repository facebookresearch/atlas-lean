/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Imperfectly calibrated pair selectors conceal exactly a bounded input discrepancy.**
Fix $0<e<1/2$ and a finite label alphabet. Two iid candidates are drawn and one is
retained. Either position is returned with
conditional probability at least $e$, but the selection rules in the two experiments
need not be the same. If the retained label laws coincide, their source variation
distance $d$ satisfies $2d\le(1-2e)(1-d^2)$. Every discrepancy in this range is
actually concealed by two binary sources, including its positive boundary. This is
ambiguity in the source, not approximation error for a single known selector.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(a), pp. 37–38, gives the finite-law variation metric. The
sharp inverse bound for pair selection is proved here. -/
theorem pair_winner_inverse_modulus (e : ℝ) (pe : e ∈ Ioo (0 : ℝ) (1 / 2)) :
    let B := fun (p t : ℝ) => p^2+2*t*p*(1-p)
    (∀ (I : Type) [Fintype I] (p q : I → ℝ), (∀ i,0≤p i ∧ 0≤q i) →
      (∑ i,p i)=1 → (∑ i,q i)=1 → ∀ A C : I → I → ℝ,
      (∀ i j,A i j∈Icc e (1-e) ∧ C i j∈Icc e (1-e)) →
      let read := fun (s : I → Bool) (v : I → ℝ) (f : I → I → ℝ) =>
        ∑ i,∑ j,v i*v j*(f i j*(if s i then 1 else 0)+(1-f i j)*(if s j then 1 else 0))
      (∀ s,read s p A=read s q C) → let d := (∑ i,|p i-q i|)/2
        2*d≤(1-2*e)*(1-d^2)) ∧
      ∀ d ∈ Icc (0:ℝ) 1,2*d≤(1-2*e)*(1-d^2) ↔
        ∃ x ∈ Icc e (1-e),∃ y ∈ Icc e (1-e),B ((1+d)/2) x=B ((1-d)/2) y := by
  intro B; have ke : 0<1-2*e := by linarith only [pe.2]
  have range p q (r : B p e≤B q (1-e)) : 2*(p-q)≤(1-2*e)*(1-(p-q)^2) := by
    dsimp only [B] at r; nlinarith only [r,mul_nonneg ke.le (sq_nonneg (p+q-1))]
  constructor
  · intro I _ p q nn mass tot A C rate read same
    classical
    let s := fun i => decide (q i<p i); let z := fun i => if s i then (1:ℝ) else 0
    let m := fun v : I → ℝ => ∑ i,v i*z i
    let G := fun (t u v : ℝ) => u*v+t*(u*(1-v)+(1-u)*v)
    have factor (v : I → ℝ) (V : ∑ i,v i=1) t :
        (∑ i,∑ j,v i*v j*G t (z i) (z j))=B (m v) t := by
      have comp : ∑ i,v i*(1-z i)=1-m v := by simp_rw [mul_sub,mul_one]; rw [sum_sub_distrib,V]
      have id i j : v i*v j*G t (z i) (z j)=(v i*z i)*(v j*z j)+
          t*((v i*z i)*(v j*(1-z j))+(v i*(1-z i))*(v j*z j)) := by dsimp [G]; ring
      simp_rw [id,mul_add,sum_add_distrib,←mul_sum,←sum_mul]; rw [comp]; change _=B (m v) t
      dsimp only [B,m]; ring
    have cell i j a (h : a∈Icc e (1-e)) : G e (z i) (z j)≤a*z i+(1-a)*z j ∧
        a*z i+(1-a)*z j≤G (1-e) (z i) (z j) := by
      dsimp only [G,z]; split_ifs <;> constructor <;> linarith only [h.1,h.2]
    have lo : B (m p) e≤read s p A := by
      rw [←factor p mass]; apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (cell i j _ (rate i j).1).1 (mul_nonneg (nn i).1 (nn j).1)
    have hi : read s q C≤B (m q) (1-e) := by
      rw [←factor q tot]; apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (cell i j _ (rate i j).2).2 (mul_nonneg (nn i).2 (nn j).2)
    have id i : |p i-q i|=2*(p i*z i-q i*z i)-(p i-q i) := by
      by_cases h : q i<p i
      · simp [z,s,h,abs_of_pos (sub_pos.mpr h)]; ring
      · simp [z,s,h,abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]
    have gap : (∑ i,|p i-q i|)/2=m p-m q := by
      simp_rw [id]; rw [sum_sub_distrib,←mul_sum,sum_sub_distrib,sum_sub_distrib,mass,tot]
      dsimp only [m]; ring
    rw [gap]; exact range _ _ ((lo.trans_eq (same s)).trans hi)
  · intro d hd; let p := (1+d)/2; let q := (1-d)/2
    have wide : B p e≤B q (1-e) ↔ 2*d≤(1-2*e)*(1-d^2) := by
      dsimp only [B,p,q]; constructor <;> intro h <;> linarith only [h]
    have qpos : 0≤q*(1-q) := by dsimp only [q]; apply mul_nonneg <;> linarith only [hd.1,hd.2]
    have ppos : 0≤p*(1-p) := by dsimp only [p]; apply mul_nonneg <;> linarith only [hd.1,hd.2]
    have mono a (h : 0≤a*(1-a)) x y (xy : x≤y) : B a x≤B a y := by
      dsimp only [B]; nlinarith only [mul_nonneg h (sub_nonneg.mpr xy)]
    constructor
    · intro h; have lt : d<1 := lt_of_le_of_ne hd.2 (by rintro rfl; norm_num at h)
      have den : 0<2*q*(1-q) := by
        have hq : 0<q := by dsimp only [q]; linarith only [lt]
        have cq : 0<1-q := by dsimp only [q]; linarith only [hd.1]
        positivity
      let y := (B p e-q^2)/(2*q*(1-q))
      have diff : B p e-B q e=d := by dsimp only [B,p,q]; ring
      refine ⟨e,⟨le_rfl,by linarith only [pe.2]⟩,y,⟨?_,?_⟩,?_⟩
      · apply (le_div_iff₀ den).mpr; dsimp only [B] at diff; linarith only [diff,hd.1]
      · apply (div_le_iff₀ den).mpr; have b := wide.mpr h; dsimp only [B] at b; linarith only [b]
      · have id := div_mul_cancel₀ (B p e-q^2) den.ne'
        change y*(2*q*(1-q))=B p e-q^2 at id
        change B p e=B q y; dsimp only [B] at id ⊢; linarith only [id]
    · rintro ⟨x,hx,y,hy,eq⟩
      exact wide.mp (((mono p ppos _ _ hx.1).trans_eq eq).trans (mono q qpos _ _ hy.2))

end MathlibExt.Probability
