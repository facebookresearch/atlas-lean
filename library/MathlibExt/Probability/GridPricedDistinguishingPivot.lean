/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Grid-constrained tests for two advantages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference by event advantages. The
shared two-advantage criterion, integer tickets and sharp pivot rounding are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.GridPricedDistinguishingPivot
open Finset

/-- **Worst of two signed advantages of an integer-ticket test.** On ordinary
outcomes $i$ the signed masses are $d_i,e_i$. The pivot contributes $a$ to the
first contrast and $-b$ to the second per ticket. For valid ticket counts and contrasts
that are differences of probability laws, dividing the score by the common positive
ticket denominator gives the smaller acceptance advantage. Otherwise this is a signed score.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference via event probabilities.
The two-contrast ticket score and its distinguished pivot are defined here. -/
def score {I : Type*} [Fintype I] (d e : I → ℝ) (a b : ℝ) (x : I → ℤ) (k : ℤ) :=
  min ((∑ i,d i*(x i:ℝ))+a*k) ((∑ i,e i*(x i:ℝ))-b*k)

/-- **A strict ordinary-outcome margin makes pivot rounding the entire price of the grid.**
At the pivot take $a,b>0$. Each of finitely many ordinary outcomes gets either zero or all $N$
tickets according to the sign of $W_i=bd_i+ae_i$. Suppose the corresponding continuous pivot
crossing $t$ lies in $[0,N)$. If every $|W_i|$ exceeds $a+b$ times the cheaper pivot rounding
loss, these ordinary allocations are forced at every optimum. Only the lower and upper
neighboring pivot counts can attain the maximum; both do exactly at a tie. The formula uses the
unnormalized ticket score and permits zero rounding loss.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan uses acceptance advantages to distinguish laws. The shared
two-contrast optimization and its exact integer rounding cost are derived here. -/
theorem optimum {I : Type*} [Fintype I] (d e : I → ℝ) (a b : ℝ) (N : ℤ) (pa : 0 < a) (pb : 0 < b) :
    let W := fun i ↦ b*d i+a*e i; let ref := fun i ↦ if 0<W i then N else 0
    let D := ∑ i,d i*(ref i:ℝ); let E := ∑ i,e i*(ref i:ℝ)
    let t := (E-D)/(a+b); let f := ⌊t⌋; let L := a*(t-f); let H := b*((f:ℝ)+1-t)
    let fee := min L H; let best := D+a*t-fee
    let ok := fun (x : I → ℤ) k ↦ (∀ i,0≤x i ∧ x i≤N) ∧ 0≤k ∧ k≤N
    0≤t → t<N → (∀ i,(a+b)*fee < |W i|) →
      IsGreatest {v | ∃ x k,ok x k ∧ v=score d e a b x k} best ∧
      ∀ x k,ok x k → (score d e a b x k=best ↔ x=ref ∧
        ((k=f ∧ L≤H) ∨ (k=f+1 ∧ H≤L))) := by
  classical
  intro W ref D E t f L H fee best ok lo hi margin
  have den := add_pos pa pb; have cross : t*(a+b)=E-D := div_mul_cancel₀ _ den.ne'
  have fl : (f:ℝ)≤t := Int.floor_le _; have up : t<(f:ℝ)+1 := Int.lt_floor_add_one _
  have pf : (0:ℤ)≤f := Int.le_floor.mpr (by simpa using lo)
  have hf : f<N := Int.floor_lt.mpr hi
  have posN : 0≤N := by omega
  have feeL : fee≤L := min_le_left ..; have feeH : fee≤H := min_le_right ..
  have grid (k : ℤ) : score d e a b ref k≤best ∧ (score d e a b ref k=best ↔
      (k=f ∧ L≤H) ∨ (k=f+1 ∧ H≤L)) := by
    change min (D+a*k) (E-b*k)≤best ∧ (min (D+a*k) (E-b*k)=best ↔ _)
    by_cases small : k≤f
    · have kk : (k:ℝ)≤f := by exact_mod_cast small
      have add := mul_nonneg (sub_nonneg.mpr (kk.trans fl)) den.le
      rw [min_eq_left (by nlinarith only [cross,add] : D+a*k≤E-b*k)]
      have diff := mul_nonneg pa.le (sub_nonneg.mpr kk); dsimp only [best,L] at *
      constructor
      · linarith only [feeL,diff]
      · constructor
        · intro eq; left; have z : k=f := by
            by_contra ne; have lt : (k:ℝ)<f := by exact_mod_cast lt_of_le_of_ne small ne
            nlinarith only [mul_pos pa (sub_pos.mpr lt),eq,feeL]
          subst k; exact ⟨rfl,by linarith only [feeH,eq]⟩
        · rintro (⟨rfl,h⟩|⟨z,_⟩)
          · change _=D+a*t-min (a*(t-f)) H; rw [min_eq_left h]; ring
          · omega
    · have big : f+1≤k := by omega
      have kk : (f:ℝ)+1≤k := by exact_mod_cast big
      have add := mul_nonneg (sub_nonneg.mpr (up.le.trans kk)) den.le
      rw [min_eq_right (by nlinarith only [cross,add] : E-b*k≤D+a*k)]
      have diff := mul_nonneg pb.le (sub_nonneg.mpr kk); dsimp only [best,H] at *
      constructor
      · nlinarith only [cross,feeH,diff]
      · constructor
        · intro eq; right; have z : k=f+1 := by
            by_contra ne; have lt : (f:ℝ)+1<k := by exact_mod_cast lt_of_le_of_ne big (Ne.symm ne)
            nlinarith only [cross,mul_pos pb (sub_pos.mpr lt),eq,feeH]
          subst k; push_cast at eq; exact ⟨rfl,by nlinarith only [cross,feeL,eq]⟩
        · rintro (⟨rfl,_⟩|⟨rfl,h⟩)
          · omega
          · change _=D+a*t-min L (b*((f:ℝ)+1-t)); rw [min_eq_right h]
            push_cast; nlinarith only [cross]
  have outside x k (can : ok x k) (ne : x≠ref) : score d e a b x k<best := by
    let cost := fun i ↦ W i*((ref i:ℝ)-(x i:ℝ))
    have bound i : 0≤cost i ∧ (x i≠ref i → |W i| ≤ cost i) := by
      have limits := can.1 i
      have left : (0:ℝ)≤x i := by exact_mod_cast (can.1 i).1
      have right : (x i:ℝ)≤N := by exact_mod_cast (can.1 i).2
      by_cases h : 0<W i
      · have eq : ref i=N := ite_eq_left h; dsimp only [cost]; rw [eq,abs_of_pos h]
        refine ⟨mul_nonneg h.le (sub_nonneg.mpr right),?_⟩; intro nz
        have z : (x i:ℝ)+1≤N := by exact_mod_cast (show x i+1≤N by omega)
        nlinarith only [mul_nonneg h.le (show 0≤(N:ℝ)-x i-1 by linarith)]
      · have eq : ref i=0 := ite_eq_right h; dsimp only [cost]
        rw [eq,abs_of_nonpos (le_of_not_gt h)]
        push_cast; refine ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith),?_⟩; intro nz
        have z : (1:ℝ)≤x i := by exact_mod_cast (show 1≤x i by omega)
        nlinarith only [mul_nonneg (neg_nonneg.mpr (le_of_not_gt h)) (sub_nonneg.mpr z)]
    obtain ⟨i,nz⟩ : ∃ i,x i≠ref i := by by_contra! eq; exact ne (funext eq)
    have lost := (margin i).trans_le (((bound i).2 nz).trans
      (single_le_sum (fun j _ ↦ (bound j).1) (mem_univ i)))
    let X := ∑ i,d i*(x i:ℝ); let Y := ∑ i,e i*(x i:ℝ)
    have identity : (∑ i,cost i)=b*(D-X)+a*(E-Y) := by
      dsimp only [D,E,X,Y]; simp only [←sum_sub_distrib,mul_sum,←sum_add_distrib]
      apply sum_congr rfl; intro j _; dsimp [cost,W]; ring
    by_contra! wrong; have l := wrong.trans (min_le_left (X+a*k) (Y-b*k))
    have h := wrong.trans (min_le_right (X+a*k) (Y-b*k))
    dsimp only [best] at l h; nlinarith only [lost,identity,congrArg (b*·) cross,
      mul_nonneg pb.le (sub_nonneg.mpr l),mul_nonneg pa.le (sub_nonneg.mpr h),congrArg (a*·) cross]
  have refok i : 0≤ref i ∧ ref i≤N := by dsimp [ref]; split <;> omega
  constructor
  · refine ⟨?_,?_⟩
    · by_cases h : L≤H
      · exact ⟨ref,f,⟨refok,pf,hf.le⟩,((grid f).2.mpr (.inl ⟨rfl,h⟩)).symm⟩
      · exact ⟨ref,f+1,⟨refok,by omega,by omega⟩,((grid _).2.mpr (.inr ⟨rfl,le_of_not_ge h⟩)).symm⟩
    · rintro _ ⟨x,k,can,rfl⟩; by_cases z : x=ref
      · subst x; exact (grid k).1
      · exact (outside x k can z).le
  · intro x k can; by_cases z : x=ref
    · subst x; simp only [true_and]; exact (grid k).2
    · exact ⟨fun e ↦ ((outside x k can z).ne e).elim,fun e ↦ (z e.1).elim⟩

end MathlibExt.Probability.GridPricedDistinguishingPivot
