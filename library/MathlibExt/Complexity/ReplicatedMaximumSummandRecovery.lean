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

/-- **A maximum-repeat arm orients both summands, even from just a histogram prefix.**
Two nonnegative integer observations have independent laws. Record their sum, then in another
arm replace the first observation by the maximum of two independent copies and record the new
sum. The pair of copies is jointly independent of the second summand.
Fix any nonnegative integer cutoff. If both sources have positive mass at zero, the two sum
histograms through that cutoff determine the same prefixes of the two separate laws, with their
roles distinguished. Algebraically, the two candidate first-summand sequences must be
nonnegative; the second-summand sequences may even be signed above zero. All four must have
strictly positive zeroth entries. Neither a support bound nor tail normalization is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent draws on a finite space
with positive masses. The orientation and coefficient recovery with a maximum-repeat observation
is proved here. -/
theorem replicated_maximum_summand_recovery (N : ℕ) (f g F G : ℕ → ℝ)
    (nf : ∀ i, 0 ≤ f i) (nF : ∀ i, 0 ≤ F i)
    (pf : 0 < f 0) (pg : 0 < g 0) (pF : 0 < F 0) (pG : 0 < G 0) :
    let mx := fun (a : ℕ → ℝ) i => a i*(2*(∑ j∈range i,a j)+a i)
    let C := fun (a b : ℕ → ℝ) n => ∑ i∈range (n+1),a i*b (n-i)
    ((∀ i≤N,C f g i=C F G i ∧ C (mx f) g i=C (mx F) G i) ↔
      ∀ i≤N,f i=F i ∧ g i=G i) := by
  intro mx C; have congrMx (a b : ℕ → ℝ) (i : ℕ) (eq : ∀ j ≤ i, a j=b j) : mx a i=mx b i := by
    have v : (∑ j∈range i,a j)=∑ j∈range i,b j := sum_congr rfl fun j hj => eq _
      (mem_range.mp hj).le
    dsimp only [mx]; rw [eq i le_rfl,v]
  constructor
  · intro obs
    have first : f 0*g 0=F 0*G 0 ∧ f 0*f 0*g 0=F 0*F 0*G 0 := by
      simpa [C,mx] using obs 0 (Nat.zero_le N)
    have z : f 0=F 0 := by
      apply mul_right_cancel₀ (mul_pos pF pG).ne'
      linear_combination first.2-f 0*first.1
    have y : g 0=G 0 := mul_left_cancel₀ pF.ne' (z ▸ first.1)
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; rcases n with _|n; · exact ⟨z,y⟩
      let m := n+1
      have h0 : 0<m := Nat.succ_pos n
      have e j (hj : j<m) := ih j hj (hj.le.trans hn)
      have split (a b A B : ℕ → ℝ) (eq : C a b m=C A B m)
          (u : ∀ j<m,a j=A j) (v : ∀ j<m,b j=B j) :
          a 0*b m+a m*b 0=A 0*B m+A m*B 0 := by
        let r := fun i => a i*b (m-i); let s := fun i => A i*B (m-i)
        have mid : ∑ i∈range n,r (i+1)=∑ i∈range n,s (i+1) := by
          apply sum_congr rfl; intro i hi; have l := mem_range.mp hi
          dsimp only [r,s]; rw [u _ (by omega),v _ (by omega)]
        change ∑ i∈range (m+1),r i=∑ i∈range (m+1),s i at eq
        rw [sum_range_succ r m,sum_range_succ s m] at eq
        rw [sum_range_succ' r n,sum_range_succ' s n,mid] at eq
        dsimp only [r,s] at eq; simp only [Nat.sub_zero,Nat.sub_self] at eq; linarith only [eq]
      have a := split _ _ _ _ (obs m hn).1 (fun j hj => (e j hj).1) (fun j hj => (e j hj).2)
      have b := split _ _ _ _ (obs m hn).2 (fun j hj => congrMx _ _ _ fun l hl =>
        (e l (hl.trans_lt hj)).1) (fun j hj => (e j hj).2)
      have sums : (∑ j∈range m,f j)=∑ j∈range m,F j := sum_congr rfl fun j hj => (e _
        (mem_range.mp hj)).1
      let S := ∑ i∈range m,f i
      have low : f 0≤S := single_le_sum (fun j _ => nf j) (mem_range.mpr h0)
      rw [←z,←y] at a; dsimp only [mx] at b; rw [←sums,←z,←y] at b
      simp only [range_zero,sum_empty,mul_zero,zero_add] at b
      have price : 0<2*S+f m+F m-f 0 := by linarith only [low,pf,nf m,nF m]
      have id : (f m-F m)*((2*S+f m+F m-f 0)*g 0)=0 := by
        dsimp only [S]; linear_combination b-f 0*a
      have same := sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_right (mul_pos price pg).ne')
      rw [same] at a; exact ⟨same,mul_left_cancel₀ pf.ne' (add_right_cancel a)⟩
  · intro eq i hi; have aux (a b : ℕ → ℝ) (e : ∀ j ≤ i, a j=b j) : C a g i=C b G i := by
      apply sum_congr rfl; intro j hj; have l : j ≤ i := by have := mem_range.mp hj; omega
      rw [e j l,(eq _ ((Nat.sub_le ..).trans hi)).2]
    exact ⟨aux _ _ fun j hj => (eq _ (hj.trans hi)).1,aux _ _ fun j hj =>
      congrMx _ _ j fun v hv => (eq _ (hv.trans (hj.trans hi))).1⟩

end MathlibExt.Probability
