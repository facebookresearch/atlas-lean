/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Selective midpoint registration on walk bridges

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes finite random-walk transitions. The
endpoint-conditioned two-dose experiment and its identifiability criterion are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.DoubleDoseMidpointBridges
open Finset

/-- **Conditional midpoint share after endpoint-specific bridge selection.** Start
at $o$, take two transitions and retain paths ending at $j$. If the midpoint is $i$,
multiply its weight by the $k$th power of its positive efficiency. Only the normalized
midpoint histogram is visible; endpoint frequencies are not supplied.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan uses walk matrices to encode transitions. The
endpoint-conditioned midpoint detector with two exposure levels is defined here. -/
noncomputable def readout {I : Type*} [Fintype I] (P : I → I → ℝ) (e : I → ℝ) (o j i : I) (k : ℕ) :=
  e i^k*P o i*P i j/(∑ s,(e s^k*P o s*P s j))

/-- **A second detector dose at one terminal state fixes a positive stochastic kernel.**
The starting state is fixed in both models. Read all terminal-conditioned midpoint
histograms once at unit dose and, for just one specified terminal, again at double
dose. On a finite nonempty state space, with strictly positive kernels of row sum
one and positive efficiencies, agreement fixes every transition. Exactly one
common multiplicative factor in the efficiencies remains unobservable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan represents finite walks by transition matrices.
The sparse double-dose bridge experiment and its identifiability criterion are derived here. -/
theorem identify {I : Type*} [Fintype I] (o z : I) (P Q : I → I → ℝ) (e E : I → ℝ)
    (pos : ∀ i j, 0 < P i j ∧ 0 < Q i j) (gain : ∀ i, 0 < e i ∧ 0 < E i)
    (unit : ∀ i, (∑ j, P i j) = 1 ∧ (∑ j, Q i j) = 1) :
    ((∀ j i,readout P e o j i 1=readout Q E o j i 1) ∧
      (∀ i,readout P e o z i 2=readout Q E o z i 2)) ↔ P=Q ∧ ∃ h>0,∀ i,E i=h*e i := by
  classical
  let _ : Nonempty I := ⟨o⟩
  let W := fun (p : I → I → ℝ) (a : I → ℝ) (k : ℕ) j i ↦ a i^k*p o i*p i j
  let Z := fun p a k j ↦ ∑ i,W p a k j i
  have pZ k j : 0<Z P e k j := sum_pos
    (fun i _ ↦ mul_pos (mul_pos (pow_pos (gain i).1 _) (pos o i).1) (pos i j).1) univ_nonempty
  have qZ k j : 0<Z Q E k j := sum_pos
    (fun i _ ↦ mul_pos (mul_pos (pow_pos (gain i).2 _) (pos o i).2) (pos i j).2) univ_nonempty
  constructor
  · rintro ⟨h1,h2⟩; let t := fun k j ↦ Z Q E k j/Z P e k j
    have pt k j : 0<t k j := div_pos (qZ k j) (pZ k j)
    have cross k j i (h : readout P e o j i k=readout Q E o j i k) :
        W Q E k j i=t k j*W P e k j i := by
      have eq := (div_eq_div_iff (pZ k j).ne' (qZ k j).ne').mp h
      dsimp only [t]; field_simp [(pZ k j).ne']; linear_combination -eq
    let h := t 2 z/t 1 z; have ph : 0<h := div_pos (pt ..) (pt ..)
    have scale i : E i=h*e i := by
      have a := cross 1 z i (h1 z i); have b := cross 2 z i (h2 i)
      dsimp only [W,pow_one] at a b; dsimp only [h]; field_simp [(pt 1 z).ne']
      apply mul_right_cancel₀
        (mul_ne_zero (mul_ne_zero (gain i).1.ne' (pos o i).1.ne') (pos i z).1.ne')
      linear_combination b-E i*a
    let r := fun i ↦ Q o i/P o i
    have pr i : 0<r i := div_pos (pos o i).2 (pos o i).1
    have rEq i : Q o i=r i*P o i := (div_mul_cancel₀ _ (pos o i).1.ne').symm
    have state i j : h*r i*Q i j=t 1 j*P i j := by
      have eq := cross 1 j i (h1 j i); dsimp only [W,pow_one] at eq
      rw [scale,rEq i] at eq; apply mul_left_cancel₀ (mul_ne_zero (gain i).1.ne' (pos o i).1.ne')
      linear_combination eq
    have col j : h*r o*r j=t 1 j := by
      have eq := state o j; rw [rEq] at eq
      apply mul_right_cancel₀ (pos o j).1.ne'; linear_combination eq
    have tilt i j : r i*Q i j=r o*(P i j*r j) := by
      have eq := state i j; rw [←col] at eq; apply mul_left_cancel₀ ph.ne'; linear_combination eq
    have harm i : r i=r o*(∑ j,P i j*r j) := by
      calc r i = ∑ j,r i*Q i j := by rw [←mul_sum,(unit i).2,mul_one]
           _ = _ := by simp only [tilt,←mul_sum]
    obtain ⟨s,_,minS⟩ := exists_mem_eq_inf' (s := (univ : Finset I)) univ_nonempty r
    obtain ⟨b,_,maxB⟩ := exists_mem_eq_sup' (s := (univ : Finset I)) univ_nonempty r
    have low j : r s≤r j := minS ▸ inf'_le _ (mem_univ j)
    have hi j : r j≤r b := maxB ▸ le_sup' _ (mem_univ j)
    have bounds i : r s≤(∑ j,P i j*r j) ∧ (∑ j,P i j*r j)≤r b := by
      have av x : (∑ j,P i j*x)=x := by rw [←sum_mul,(unit i).1,one_mul]
      constructor
      · rw [←av (r s)]
        exact sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (low j) (pos i j).1.le)
      · rw [←av (r b)]; exact sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hi j) (pos i j).1.le)
    have one : r o=1 := by
      apply le_antisymm
      · apply le_of_mul_le_mul_right _ (pr s); rw [one_mul]
        exact (mul_le_mul_of_nonneg_left (bounds s).1 (pr o).le).trans_eq (harm s).symm
      · apply le_of_mul_le_mul_right _ (pr b); rw [one_mul]
        exact (harm b).trans_le (mul_le_mul_of_nonneg_left (bounds b).2 (pr o).le)
    have eqs j : r j=r s := by
      apply le_antisymm _ (low j); by_contra! lt
      have v := sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (low j) (pos s j).1.le)
        ⟨j,mem_univ j,mul_lt_mul_of_pos_left lt (pos s j).1⟩
      rw [←sum_mul,(unit s).1,one_mul] at v; have eq := harm s; rw [one,one_mul] at eq; linarith
    have all j : r j=1 := (eqs j).trans ((eqs o).symm.trans one)
    refine ⟨?_,h,ph,scale⟩; funext i j; have eq := tilt i j; simpa [all] using eq.symm
  · rintro ⟨rfl,h,ph,sc⟩
    have all j i k : readout P e o j i k=readout P E o j i k := by
      have w j i : W P E k j i=h^k*W P e k j i := by dsimp only [W]; rw [sc,mul_pow]; ring
      change W P e k j i/Z P e k j=W P E k j i/Z P E k j
      dsimp only [Z]; simp only [w,←mul_sum]; field_simp [pow_ne_zero k ph.ne']
    exact ⟨fun j i ↦ all j i 1,fun i ↦ all z i 2⟩

end MathlibExt.Probability.DoubleDoseMidpointBridges
