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

/-- **Odd-panel readings constrain the joint two- and four-vote unanimity tradeoff.**
Given signed bias $\pm x_i$, draw votes independently with plus probability $(1\pm x_i)/2$.
Use a known nonempty finite grid of distinct $0<x_i<1$ with $\sum_i |d_i|<1$. Retain the
rescaled successive odd-majority differences, including the one-vote mean. Compare
four-vote unanimity to
an arbitrary multiple of two-vote unanimity. Every value between the two explicit
bounds is attainable without changing those odd readings. The extremizing excess
mass switches sites: it belongs at the squared magnitude nearest to, or farthest
from, twice the multiplier minus three, not necessarily at the ends of the grid.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.1, p. 43, defines odd-panel majority. The even-panel
uncertainty left after odd-majority observations is proved here. -/
theorem odd_panel_folded_prior_slack {I : Type*} [Fintype I] (x d : I → ℝ)
    (inj : Function.Injective x) (box : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (lo hi : I) (c : ℝ)
    (small : ∀ i, (x lo ^ 2 - (2 * c - 3)) ^ 2 ≤ (x i ^ 2 - (2 * c - 3)) ^ 2)
    (large : ∀ i, (x i ^ 2 - (2 * c - 3)) ^ 2 ≤ (x hi ^ 2 - (2 * c - 3)) ^ 2)
    (slack : ∑ i, |d i| < 1) :
    let M := fun (z : I → ℝ) (k : ℕ) => ∑ i,z i*x i*(1-(x i)^2)^k
    let C := fun a : ℝ => (1+6*a^2+a^4)/8-c*(1+a^2)/2
    let U := fun (p q : I → ℝ) => ∑ i,(p i+q i)*C (x i)
    let A := ∑ i,|d i| *C (x i); let s := 1-∑ i,|d i|
    let fit := fun (p q : I → ℝ) => (∀ i,0≤p i ∧ 0≤q i) ∧ (∑ i,(p i+q i))=1 ∧
      ∀ k≤Fintype.card I,M (p-q) k=M d k
    ∀ v : ℝ,(∃ p q,fit p q ∧ U p q=v) ↔ v∈Icc (A+s*C (x lo)) (A+s*C (x hi)) := by
  classical
  intro M C U A s fit; have ps : 0<s := sub_pos.mpr slack
  let Y := fun i => 1-(x i)^2
  have yi : Function.Injective Y := by
    intro i j h; apply inj; apply (sq_eq_sq₀ (box i).1.le (box j).1.le).mp
    dsimp only [Y] at h; linarith only [h]
  have identify p q (h : fit p q) i : p i-q i=d i := by
    let w := fun j => (p j-q j-d j)*x j
    have mom k (hk : k≤Fintype.card I) : ∑ j,w j*(Y j)^k=0 := by
      have eq := h.2.2 k hk
      dsimp only [M,Pi.sub_apply] at eq
      rw [←sub_eq_zero,←sum_sub_distrib] at eq
      convert eq using 1; apply sum_congr rfl; intro j _; dsimp only [w,Y]; ring
    have isolate (S : Finset I) k (hk : k+S.card≤Fintype.card I) :
        ∑ j,w j*(Y j)^k*(∏ l∈S,(Y j-Y l))=0 := by
      induction S using Finset.induction_on generalizing k with
      | empty => simpa using mom k (by simpa using hk)
      | insert a T ha ih =>
        have one := ih (k+1) (by rw [card_insert_of_notMem ha] at hk; omega)
        have zero := ih k (by rw [card_insert_of_notMem ha] at hk; omega)
        simp_rw [prod_insert ha]; have eq j : w j*(Y j)^k*((Y j-Y a)*∏ l∈T,(Y j-Y l))=
            w j*(Y j)^(k+1)*(∏ l∈T,(Y j-Y l))-Y a*(w j*(Y j)^k*∏ l∈T,(Y j-Y l)) := by
              rw [pow_succ]; ring
        simp_rw [eq]; rw [sum_sub_distrib,←mul_sum,one,zero]; ring
    let S := (univ : Finset I).erase i
    have eq := isolate S 0 (by simp [S])
    have out j (hji : j≠i) : (∏ l∈S,(Y j-Y l))=0 :=
      prod_eq_zero (mem_erase.mpr ⟨hji,mem_univ _⟩) (sub_self _)
    have one : (∏ l∈S,(Y i-Y l))≠0 :=
      prod_ne_zero_iff.mpr fun l hl => sub_ne_zero.mpr (yi.ne (Ne.symm (mem_erase.mp hl).1))
    rw [sum_eq_single i (fun j _ hj => by rw [out j hj,mul_zero]) (by simp)] at eq
    rw [pow_zero,mul_one] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right one)).resolve_right
      (box i).1.ne')
  have mono (i j : I) (h : (x i^2-(2*c-3))^2≤(x j^2-(2*c-3))^2) : C (x i)≤C (x j) := by
    dsimp only [C]; linarith only [h]
  intro v; constructor
  · rintro ⟨p,q,f,rfl⟩; let g := fun i => p i+q i-|d i|
    have nn i : 0≤g i := by
      dsimp only [g]; rw [←identify p q f i]; rcases le_or_gt (q i) (p i) with e|e
      · rw [abs_of_nonneg (sub_nonneg.mpr e)]; linarith only [(f.1 i).2]
      · rw [abs_of_neg (sub_neg.mpr e)]; linarith only [(f.1 i).1]
    have tot : ∑ i,g i=s := by dsimp only [g,s]; rw [sum_sub_distrib,f.2.1]
    have id : U p q=A+∑ i,g i*C (x i) := by
      dsimp only [U,A,g]; simp_rw [sub_mul]; rw [sum_sub_distrib]; ring
    have low := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (mono _ _ (small i)) (nn i)
    have high := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (mono _ _ (large i)) (nn i)
    rw [←sum_mul,tot] at low
    rw [←sum_mul,tot] at high
    rw [id]
    exact ⟨by linarith only [low],by linarith only [high]⟩
  · intro h; let l := A+s*C (x lo); let r := A+s*C (x hi)
    let t := if l=r then 0 else (v-l)/(r-l)
    have lr : l≤r := by
      dsimp only [l,r]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mono _ _ (large lo)) ps.le)
    have ht : 0≤t ∧ t≤1 ∧ l+t*(r-l)=v := by
      dsimp only [t]; split_ifs with eq
      · have ve : v=l := le_antisymm (h.2.trans_eq eq.symm) h.1; rw [ve]; norm_num
      · have gap := sub_pos.mpr (lt_of_le_of_ne lr eq); have e := div_mul_cancel₀ (v-l) gap.ne'
        exact ⟨div_nonneg (sub_nonneg.mpr h.1) gap.le,
          (div_le_one gap).mpr (by linarith only [h.2]),by linarith only [e]⟩
    let g := fun i => (if lo=i then s*(1-t) else 0)+(if hi=i then s*t else 0)
    let p := fun i => (|d i|+g i+d i)/2; let q := fun i => (|d i|+g i-d i)/2
    have nn i : 0≤g i := by
      dsimp only [g]; split_ifs <;>
        nlinarith only [mul_nonneg ps.le (sub_nonneg.mpr ht.2.1),mul_nonneg ps.le ht.1]
    have add i : p i+q i=|d i|+g i := by dsimp only [p,q]; ring
    have sub : p-q=d := by funext i; dsimp only [Pi.sub_apply,p,q]; ring
    have E (f : I → ℝ) : (∑ i,g i*f i)=s*(1-t)*f lo+s*t*f hi := by
      simp [g,add_mul,ite_mul,sum_add_distrib]
    refine ⟨p,q,⟨?_,?_,fun k _ => by rw [sub]⟩,?_⟩
    · intro i
      dsimp only [p,q]
      exact ⟨by linarith only [nn i,neg_le_abs (d i)],by linarith only [nn i,le_abs_self (d i)]⟩
    · simp_rw [add]
      rw [sum_add_distrib]
      have e := E (fun _ => 1)
      simp only [mul_one] at e
      rw [e]
      dsimp only [s]
      ring
    · dsimp only [U]; simp_rw [add,add_mul]; rw [sum_add_distrib,E]; dsimp only [l,r] at ht
      change A+_=v; linear_combination ht.2.2

end MathlibExt.Probability
