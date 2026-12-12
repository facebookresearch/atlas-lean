/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Correlation history of a product-sign walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan uses transitions to evolve finite walks. The
product sensor and its hidden-factor calibration are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ProductSignWalkCorrelationInverse
open Finset

/-- **Raw lag moment $E[X_0Y_0X_nY_n]$ of two independent time-homogeneous
binary Markov walks started in stationarity.**
The stationary sign means are $a,b$ and the nonconstant transition eigenvalues
are $r,s$. No separate observations of either walk are made.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes walk evolution by a transition matrix.
This product-only sign readout is defined here. -/
def lag (a b r s : ℝ) (n : ℕ) :=
  (a^2+(1-a^2)*r^n)*(b^2+(1-b^2)*s^n)

private theorem filterMom (w x W X : Fin 4 → ℝ) (L : List ℝ) (n N : ℕ) (room : n + L.length ≤ N)
    (obs : ∀ k ≤ N, (∑ i, w i * x i ^ k) = ∑ i, W i * X i ^ k) :
    (∑ i,w i*(L.map (fun z ↦ x i-z)).prod*x i^n)=∑ i,W i*(L.map (fun z ↦ X i-z)).prod*X i^n := by
  induction L generalizing n with
  | nil => simpa using obs n (by simpa using room)
  | cons z L ih =>
    simp only [List.length_cons] at room
    have u := ih (n+1) (by omega); have v := ih n (by omega)
    simp only [List.map_cons,List.prod_cons]; simp only [Fin.sum_univ_four,pow_succ] at *
    linear_combination u-z*v

/-- **Eight product correlations and the product mean identify two ordered binary walks.**
In both stationary independent-walk models take positive, distinct persistence
rates in increasing order below one; assume the two stationary means are nonzero and strictly
between minus and plus one. At lags zero through seven, equal product correlations
together with equal product means force equality of the two rates and of both means
up to a common sign.
The labels refer to the ordering by persistence, not an observed factor label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan considers transition-defined walks. The
finite-lag factor identification and joint sign ambiguity for the hidden product are proved here.
-/
theorem identify (a b r s A B R S : ℝ) (hr : 0 < r ∧ r < s ∧ s < 1)
    (hR : 0 < R ∧ R < S ∧ S < 1) (m : 0 < a ^ 2 ∧ a ^ 2 < 1 ∧ 0 < b ^ 2 ∧ b ^ 2 < 1)
    (M : 0 < A ^ 2 ∧ A ^ 2 < 1 ∧ 0 < B ^ 2 ∧ B ^ 2 < 1) :
    (a*b=A*B ∧ ∀ n≤7,lag a b r s n=lag A B R S n) ↔
      r=R ∧ s=S ∧ ((a=A ∧ b=B) ∨ (a= -A ∧ b= -B)) := by
  let atoms := fun r s : ℝ ↦ ![r*s,r,s,1]
  let mass := fun a b : ℝ ↦ ![(1-a^2)*(1-b^2),(1-a^2)*b^2,a^2*(1-b^2),a^2*b^2]
  have expansion a b r s n : lag a b r s n=∑ i,mass a b i*atoms r s i^n := by
    simp [lag,mass,atoms,Fin.sum_univ_four,mul_pow]; ring
  constructor
  · rintro ⟨mean,obs⟩; simp_rw [expansion] at obs
    have ord x y (h : 0<x ∧ x<y ∧ y<1) : StrictMono (atoms x y) := by
      rcases h with ⟨a,b,c⟩; have d : x*y<x := by nlinarith only [mul_pos a (sub_pos.mpr c)]
      apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i
      · exact d
      · exact b
      · exact c
    have positive x y (h : 0<x^2 ∧ x^2<1 ∧ 0<y^2 ∧ y^2<1) (i : Fin 4) : 0<mass x y i := by
      obtain ⟨a,b,c,d⟩ := h; fin_cases i
      · exact mul_pos (sub_pos.mpr b) (sub_pos.mpr d)
      · exact mul_pos (sub_pos.mpr b) c
      · exact mul_pos a (sub_pos.mpr d)
      · exact mul_pos a c
    have data := filterMom (mass a b) (atoms r s) (mass A B) (atoms R S)
    have iso (w x W X : Fin 4 → ℝ) (ord : StrictMono x) (pos : ∀ i,0<w i)
        (test : ∀ L : List ℝ,L.length≤7 →
          (∑ i,w i*(L.map (fun z ↦ x i-z)).prod)=∑ i,W i*(L.map (fun z ↦ X i-z)).prod) :
        ∀ i,∃ j,x i=X j := by
      intro i; by_contra! none
      let L := ((univ.erase i).toList.map x)++(univ.toList.map X)
      have size : L.length≤7 := by simp [L,card_erase_of_mem]
      have check := test L size
      have vanish (u : ℝ) (hit : u∈L) : (L.map (fun z ↦ u-z)).prod=0 :=
        List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨u,hit,sub_self _⟩)
      have right : (∑ j,W j*(L.map (fun z ↦ X j-z)).prod)=0 := by
        apply sum_eq_zero; intro j _; apply mul_eq_zero_of_right; apply vanish
        apply List.mem_append_right; exact List.mem_map.mpr ⟨j,by simp,rfl⟩
      rw [right,sum_eq_single_of_mem i (mem_univ i)] at check
      swap
      · intro j _ ne; apply mul_eq_zero_of_right; apply vanish
        apply List.mem_append_left; exact List.mem_map.mpr ⟨j,by simpa using ne,rfl⟩
      apply (mul_ne_zero (pos i).ne' _) check
      intro zero; obtain ⟨z,hit,eq⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp zero)
      have same : z=x i := (sub_eq_zero.mp eq).symm
      subst z; rcases List.mem_append.mp hit with h|h
      · obtain ⟨j,hj,e⟩ := List.mem_map.mp h; have neq : j≠i := by simpa using hj
        exact neq (ord.injective e)
      · obtain ⟨j,_,e⟩ := List.mem_map.mp h; exact none j e.symm
    have test L (sz : L.length≤7) := data L 0 7 (by simpa using sz) obs
    have u := iso _ _ _ _ (ord r s hr) (positive a b m) (fun L h ↦ by simpa using test L h)
    have v := iso _ _ _ _ (ord R S hR) (positive A B M) (fun L h ↦ by simpa using (test L h).symm)
    have same : Set.range (atoms r s)=Set.range (atoms R S) := by
      ext k; constructor
      · rintro ⟨i,rfl⟩; obtain ⟨j,e⟩ := u i; exact ⟨j,e.symm⟩
      · rintro ⟨i,rfl⟩; obtain ⟨j,e⟩ := v i; exact ⟨j,e.symm⟩
    have rates := (ord r s hr).eq_of_range_eq (ord R S hR) same
    have one := congrFun rates 1; have two := congrFun rates 2
    change r=R at one; change s=S at two; subst R; subst S
    have get (i : Fin 4) : mass a b i=mass A B i := by
      let x := atoms r s; let L := (univ.erase i).toList.map x
      have e := test L (by simp [L,card_erase_of_mem]); simp only [pow_zero,mul_one] at e
      have only (j : Fin 4) (ne : j≠i) : (L.map (fun z ↦ x j-z)).prod=0 := by
        apply List.prod_eq_zero_iff.mpr; apply List.mem_map.mpr
        exact ⟨_,List.mem_map.mpr ⟨j,by simpa using ne,rfl⟩,sub_self _⟩
      have nz : (L.map (fun z ↦ x i-z)).prod≠0 := by
        intro zero; obtain ⟨z,mem,e⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp zero)
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem; have ne : j≠i := by simpa using hj
        exact ne ((ord r s hr).injective (sub_eq_zero.mp e).symm)
      apply mul_right_cancel₀ nz
      have collapse (w : Fin 4 → ℝ) : (∑ j,w j*(L.map (fun z ↦ x j-z)).prod)=
          w i*(L.map (fun z ↦ x i-z)).prod := sum_eq_single_of_mem i (mem_univ i)
            (fun j _ ne ↦ mul_eq_zero_of_right _ (only j ne))
      exact (collapse _).symm.trans (e.trans (collapse _))
    have e := get 2; have f := get 1; have k := get 3; dsimp [mass] at e f k
    have sq : (a-A)*(a+A)=0 := by linear_combination e+k
    rcases mul_eq_zero.mp sq with z|z
    · have eq := sub_eq_zero.mp z; subst A
      exact ⟨rfl,rfl,.inl ⟨rfl,mul_left_cancel₀ (by intro h; simp [h] at m) mean⟩⟩
    · have eq := eq_neg_of_add_eq_zero_left z; rw [eq] at mean
      refine ⟨rfl,rfl,.inr ⟨eq,?_⟩⟩; apply mul_left_cancel₀ (show A≠0 by intro h; simp [h] at M)
      linear_combination -mean
  · rintro ⟨rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> simp [lag]

end MathlibExt.Probability.ProductSignWalkCorrelationInverse
