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
open Finset
open scoped BigOperators

private theorem fiberRisk (n : ℕ) (b : ℝ) :
    (∑ j∈range (n+1),((j:ℝ)-b)^2)=(n+1:ℝ)*((b-n/2)^2+(n:ℝ)*(n+2)/12) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; push_cast; ring

/-- **Best equivariant location estimate from two unequal discrete uniform error bars.**
An upper reading overshoots an integer location by a uniform error in $[0,h]$; a lower
reading independently undershoots it by a uniform error in $[0,k]$, with $h\le k$.
At observed difference $s$, the upper error ranges from $\max(0,s-k)$ over $L_s+1$
consecutive possibilities, with $L_s=\min(s,h,h+k-s)$. An equivariant rule subtracts
this lower endpoint and a real correction $g_s$ from the upper reading. Its risk has a
unique optimum on observable gaps: $g_s=L_s/2$. The least mean squared error is
$h(h+2)(2k-h+1)/(24(k+1))$, and every departure incurs the explicit excess below.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite product laws with full support.
The equivariant squared-error optimum for two independent readings with unequal discrete uniform
errors is proved here. -/
theorem two_width_uniform_location (h k : ℕ) (hk : h ≤ k) :
    let L := fun s : ℕ => min (min s h) (h+k-s)
    let B : ℝ := ((h:ℝ)+1)*(k+1)
    let R := fun g : ℕ → ℝ => (∑ s∈range (h+k+1), ∑ j∈range (L s+1),((j:ℝ)-g s)^2)/B
    let opt := fun s => (L s:ℝ)/2
    let v : ℝ := h*(h+2)*(2*(k:ℝ)-h+1)/(24*(k+1))
    R opt=v ∧ ∀ g,R g-v=(∑ s∈range (h+k+1),(L s+1:ℝ)*(g s-opt s)^2)/B ∧
      (R g=v ↔ ∀ s≤h+k,g s=opt s) := by
  intro L B R opt v
  let E := fun n : ℕ => (n+1:ℝ)*n*(n+2)/12
  have prefixSum n : (∑ j∈range n,E j)=(n:ℝ)*(n+1)*(n+2)*(n-1)/48 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; dsimp only [E]; push_cast; ring
  have middle : (∑ s∈range (h+k+1),E (L s))=B*v := by
    rw [show h+k+1=(h+(k+1-h))+h by omega,sum_range_add,sum_range_add]
    have low i (hi : i∈range h) : E (L i)=E i := by
      congr 1; dsimp only [L]; have := mem_range.mp hi; omega
    have mid i (hi : i∈range (k+1-h)) : E (L (h+i))=E h := by
      congr 1; dsimp only [L]; have := mem_range.mp hi; omega
    have top i (hi : i∈range h) : E (L (h+(k+1-h)+i))=E (h-1-i) := by
      congr 1; dsimp only [L]; have := mem_range.mp hi; omega
    rw [sum_congr rfl low,sum_congr rfl mid,sum_congr rfl top,sum_range_reflect,prefixSum,
      sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega : h≤k+1)]
    dsimp only [B,v,E]; push_cast; field_simp; ring
  have pos : 0<B := by dsimp only [B]; positivity
  have loss g : R g-v=(∑ s∈range (h+k+1),(L s+1:ℝ)*(g s-opt s)^2)/B := by
    dsimp only [R]; simp_rw [fiberRisk]
    have term s : (L s+1:ℝ)*((g s-L s/2)^2+(L s:ℝ)*(L s+2)/12)=
        (L s+1:ℝ)*(g s-opt s)^2+E (L s) := by dsimp only [opt,E]; ring
    simp_rw [term,sum_add_distrib,middle]; field_simp [pos.ne']; ring
  refine ⟨?_,fun g => ⟨loss g,?_⟩⟩
  · have l := loss opt; simp only [sub_self,zero_pow (by decide : 2≠0),mul_zero,sum_const_zero,
      zero_div] at l; exact sub_eq_zero.mp l
  · rw [←sub_eq_zero,loss,div_eq_zero_iff,or_iff_left pos.ne',sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (by positivity) (sq_nonneg (g i-opt i)))]
    simp only [mul_eq_zero,pow_eq_zero_iff (by decide : 2≠0),sub_eq_zero,mem_range,Nat.lt_succ_iff]
    apply forall_congr'; intro i; apply imp_congr_right; intro _
    exact or_iff_right (by positivity)

end MathlibExt.Probability
