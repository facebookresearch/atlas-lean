/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Symmetric mean probes for convex hinge oracles

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates an oracle mean estimation problem.
The deterministic continuous hinge class and its minimax two-probe design are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.SymmetricHingeOracleProbes
open Finset

/-- **Uniform mean minus the symmetric two-site reading of a unit hinge.** For
$0\le t\le1$ the mean of $x\mapsto\max(0,x-t)$ on the unit interval is the area
of its right triangle. Read that hinge at $a,1-a$ and average the two responses.
Adding any affine trend to the oracle does not change this error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan poses uniform oracle averaging. This error
kernel for two symmetric deterministic probes of a continuous hinge is defined here. -/
noncomputable def err (a t : ℝ) := ((1-t)^2-max 0 (a-t)-max 0 (1-a-t))/2

/-- **The unique minimax left probe for convex hinge mixtures is half of sqrt two minus one.**
Fix any finite nonnegative weights summing to one. The knots range independently
over the unit interval. At symmetric nodes $a,1-a$ with $0\le a\le1/2$, the largest
absolute mean error is half the larger of $a^2$ and $1/4-a$. It is attained even
with all knots identical. Balancing the two obstructions gives the unique optimal
left node $(\sqrt 2-1)/2$, independent of the weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan studies average estimation by probing an
oracle. The exact hinge-mixture risk and the optimal symmetric pair for the continuous mean are
derived here. -/
theorem optimal {I : Type*} [Fintype I] (w : I → ℝ) (pos : ∀ i, 0 ≤ w i)
    (unit : ∑ i, w i = 1) :
    let risk := fun a : ℝ ↦ max (a^2) (1/4-a)/2; let z := (Real.sqrt 2-1)/2
    (∀ a∈Set.Icc (0:ℝ) (1/2),IsGreatest {v | ∃ t : I → ℝ,(∀ i,t i∈Set.Icc 0 1) ∧
      v=|∑ i,w i*err a (t i)|} (risk a)) ∧ z∈Set.Icc (0:ℝ) (1/2) ∧
      ∀ a∈Set.Icc (0:ℝ) (1/2),risk z≤risk a ∧ (risk a=risk z ↔ a=z) := by
  intro risk z
  have small a t (a0 : 0≤a) (a1 : a≤1/2) (t0 : 0≤t) (t1 : t≤1/2) :
      -risk a≤err a t ∧ err a t≤risk a := by
    have u : a^2≤2*risk a := by dsimp [risk]; linarith only [le_max_left (a^2) (1/4-a)]
    have v : 1/4-a≤2*risk a := by dsimp [risk]; linarith only [le_max_right (a^2) (1/4-a)]
    dsimp only [err]; rw [max_eq_right (by linarith : 0≤1-a-t)]
    by_cases l : t≤a
    · rw [max_eq_right (by linarith : 0≤a-t)]; constructor <;>
        nlinarith only [u,sq_nonneg t,sq_nonneg a,mul_nonneg (sub_nonneg.mpr l) (add_nonneg a0 t0)]
    · rw [max_eq_left (by linarith : a-t≤0)]; constructor
      · nlinarith only [v,sq_nonneg (t-1/2)]
      · nlinarith only [u,mul_nonneg (sub_nonneg.mpr (le_of_not_ge l)) (show 0≤1-a-t by linarith)]
  have symm a t : err a (1-t)=err a t := by
    dsimp only [err]; simp only [max_def]; split_ifs <;> ring_nf <;> linarith
  constructor
  · rintro a ⟨a0,a1⟩
    have const (t : ℝ) : (∑ i,w i*err a t)=err a t := by rw [←sum_mul,unit,one_mul]
    constructor
    · by_cases cmp : 1/4-a≤a^2
      · refine ⟨fun _ ↦ a,fun _ ↦ ⟨a0,by linarith⟩,?_⟩
        rw [const]; dsimp [err,risk]; rw [max_eq_left cmp,max_eq_right (by linarith : 0≤1-a-a)]
        simp only [sub_self,max_self,sub_zero]
        rw [abs_of_nonneg (by nlinarith [sq_nonneg a])]; ring
      · refine ⟨fun _ ↦ 1/2,fun _ ↦ ⟨by norm_num,by norm_num⟩,?_⟩
        rw [const]; dsimp [risk,err]
        rw [max_eq_right (le_of_not_ge cmp),max_eq_left (by linarith : a-1/2≤0),
          max_eq_right (by linarith : 0≤1-a-1/2)]
        rw [abs_of_nonpos (by nlinarith only [le_of_not_ge cmp,sq_nonneg a])]; ring
    · rintro _ ⟨t,ht,rfl⟩; rw [abs_le]
      have bound i : -risk a≤err a (t i) ∧ err a (t i)≤risk a := by
        by_cases l : t i≤1/2
        · exact small a (t i) a0 a1 (ht i).1 l
        · rw [←symm a (t i)]; exact small a _ a0 a1 (by linarith [(ht i).2]) (by linarith)
      have high := sum_le_sum (s := (univ : Finset I))
        (fun i _ ↦ mul_le_mul_of_nonneg_left (bound i).2 (pos i))
      have low := sum_le_sum (s := (univ : Finset I))
        (fun i _ ↦ mul_le_mul_of_nonneg_left (bound i).1 (pos i))
      rw [←sum_mul,unit,one_mul] at high low; exact ⟨low,high⟩
  · have sqrt := Real.sq_sqrt (by norm_num : (0:ℝ)≤2); have p := Real.sqrt_nonneg (2:ℝ)
    have z0 : 0<z := by dsimp [z]; nlinarith
    have z1 : z<1/2 := by dsimp [z]; nlinarith
    have eq : 1/4-z=z^2 := by dsimp [z]; nlinarith only [sqrt]
    have val : risk z=z^2/2 := by dsimp only [risk]; rw [eq,max_self]
    refine ⟨⟨z0.le,z1.le⟩,?_⟩; rintro a ⟨lo,hi⟩; rw [val]; dsimp [risk]
    have u := le_max_left (a^2) (1/4-a); have v := le_max_right (a^2) (1/4-a)
    rcases lt_trichotomy a z with l|rfl|l
    · constructor <;> first
        | linarith only [l,eq,v]
        | constructor <;> intro h <;> linarith only [h,l,eq,v]
    · rw [eq,max_self]; simp
    · have strict := mul_pos (sub_pos.mpr l) (add_pos_of_pos_of_nonneg z0 lo)
      constructor <;> first
        | nlinarith only [strict,u]
        | constructor <;> intro h <;> nlinarith only [strict,u,h,l]

end MathlibExt.Probability.SymmetricHingeOracleProbes
