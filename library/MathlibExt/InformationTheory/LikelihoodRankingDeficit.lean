/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Optimal pair-ranking accuracy and its exact deficit.**
Compare an independent positive-class observation with a negative-class observation on a
finite alphabet with class probability masses $p,q$ and $q_i>0$ for every $i$, giving a tie
half credit. Scoring by the likelihood ratio $p_i/q_i$ attains accuracy one half
plus one quarter of the absolute mass difference summed over all ordered pairs and their
reversals. A score is optimal exactly when it strictly separates every unequal likelihood
ratio in the correct direction. Reversing such a pair loses its full mass imbalance;
tying it loses half.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.11, p. 331 (likelihood ratios for two classes).
Proved here: the pair-ranking optimum, score deficit and equality cases.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem likelihood_ranking_deficit {I : Type*} [Fintype I] (p q : I → ℝ)
    (hq : ∀ i, 0 < q i) (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1) :
    let s := fun i => p i/q i
    let win := fun (x y : ℝ) => if y<x then (1:ℝ) else if x=y then 1/2 else 0
    let A := fun (r : I → ℝ) => ∑ i,∑ j,p i*q j*win (r i) (r j)
    let d := fun i j => p i*q j-p j*q i
    A s=1/2+(∑ i,∑ j,|d i j|)/4 ∧ ∀ r : I → ℝ,
      A s-A r=(∑ i,∑ j,max (d i j) 0*(1-win (r i) (r j))) ∧
      A r≤A s ∧ (A r=A s ↔ ∀ i j,s j<s i → r j<r i) := by
  intro s win A d
  have flip (x y : ℝ) : win x y+win y x=1 := by
    rcases lt_trichotomy x y with h|h|h
    · simp [win,h,h.not_gt,h.ne]
    · subst y; norm_num [win]
    · simp [win,h,h.not_gt,h.ne]
  have bounds (x y : ℝ) : win x y∈Set.Icc 0 1 := by
    dsimp only [win]; split_ifs <;> constructor <;> norm_num
  have one (x y : ℝ) : win x y=1 ↔ y<x := by dsimp only [win]; split_ifs <;> simp_all
  have order i j : s j<s i ↔ 0<d i j := by
    dsimp only [s,d]; rw [div_lt_div_iff₀ (hq j) (hq i)]
    constructor <;> intro h <;> linarith
  have cell (r : I → ℝ) i j : p i*q j*win (s i) (s j)-p i*q j*win (r i) (r j)+
      (p j*q i*win (s j) (s i)-p j*q i*win (r j) (r i))=
      max (d i j) 0*(1-win (r i) (r j))+max (d j i) 0*(1-win (r j) (r i)) := by
    have f := flip (r i) (r j); have fs := flip (s i) (s j)
    have rev : d j i= -d i j := by dsimp only [d]; ring
    rw [rev]; rcases lt_trichotomy 0 (d i j) with h|h|h
    · rw [max_eq_left h.le,max_eq_right (by linarith),zero_mul,add_zero]
      have a := (one _ _).mpr ((order _ _).mpr h)
      have zero : win (s j) (s i)=0 := by linarith only [a,fs]
      rw [a,zero]; dsimp only [d]; linear_combination -(p j*q i)*f
    · rw [←h]; simp only [max_self,zero_mul,neg_zero,add_zero]
      dsimp only [d] at h; have eq : p j*q i=p i*q j := by linarith only [h]
      rw [eq]; linear_combination (p i*q j)*(fs-f)
    · rw [max_eq_right h.le,max_eq_left (by linarith),zero_mul,zero_add]
      have a := (one _ _).mpr ((order j i).mpr (by rw [rev]; linarith))
      have zero : win (s i) (s j)=0 := by linarith only [a,fs]
      rw [a,zero]; dsimp only [d]; linear_combination -(p i*q j)*f
  let P := fun (r : I → ℝ) i j => max (d i j) 0*(1-win (r i) (r j))
  have gap r : A s-A r=∑ i,∑ j,P r i j := by
    have e := sum_congr (rfl : (univ : Finset I)=univ) fun i _ =>
      sum_congr (rfl : (univ : Finset I)=univ) fun j _ => cell r i j
    change (∑ i,∑ j,_)=(∑ i,∑ j,(P r i j+P r j i)) at e
    simp_rw [sum_add_distrib,sum_sub_distrib] at e
    rw [sum_comm (f:=fun i j => p j*q i*win (s j) (s i)),
      sum_comm (f:=fun i j => p j*q i*win (r j) (r i)),
      sum_comm (f:=fun i j => P r j i)] at e
    dsimp only [A]; linarith only [e]
  have mass : (∑ i,∑ j,p i*q j)=1 := by simp_rw [←mul_sum,hq₁,mul_one,hp₁]
  have half : A (fun _ => 0)=1/2 := by
    dsimp only [A]; simp only [win,lt_self_iff_false,ite_false,ite_true]
    simp_rw [←sum_mul,mass]; ring
  have absId i j : max (d i j) 0+max (d j i) 0=|d i j| := by
    dsimp only [d]; rcases le_total (p i*q j) (p j*q i) with h|h
    · rw [max_eq_right (by linarith),max_eq_left (by linarith),abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left (by linarith),max_eq_right (by linarith),abs_of_nonneg (by linarith)]; ring
  have a := sum_congr (rfl : (univ : Finset I)=univ) fun i _ =>
    sum_congr (rfl : (univ : Finset I)=univ) fun j _ => absId i j
  simp_rw [sum_add_distrib] at a; rw [sum_comm (f:=fun i j => max (d j i) 0)] at a
  have v := gap (fun _ => 0); dsimp only [P] at v
  simp only [win,lt_self_iff_false,ite_false,ite_true] at v
  simp_rw [←sum_mul] at v; rw [half] at v
  refine ⟨by linarith only [a,v],?_⟩; intro r
  have nn i j : 0≤P r i j := mul_nonneg (le_max_right _ _) (sub_nonneg.mpr (bounds _ _).2)
  have rows i := sum_nonneg (s:=univ) fun j _ => nn i j
  refine ⟨gap r,sub_nonneg.mp ((gap r) ▸ sum_nonneg fun i _ => rows i),⟨?_,?_⟩⟩
  · intro eq i j h; have z := gap r; rw [eq,sub_self] at z
    have a := (sum_eq_zero_iff_of_nonneg (fun i _ => rows i)).mp z.symm i (mem_univ _)
    have b := (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp a j (mem_univ _)
    have pos : 0<max (d i j) 0 := lt_max_of_lt_left ((order _ _).mp h)
    exact (one _ _).mp (sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left pos.ne')).symm
  · intro h; have z i j : P r i j=0 := by
      dsimp only [P]; by_cases pos : 0<d i j
      · rw [(one _ _).mpr (h _ _ ((order _ _).mpr pos)),sub_self,mul_zero]
      · rw [max_eq_right (le_of_not_gt pos),zero_mul]
    have e := gap r; simp only [z,sum_const_zero] at e; exact (sub_eq_zero.mp e).symm

end InformationTheory
