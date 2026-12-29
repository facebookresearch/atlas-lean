/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Collision loss of Latin-square source mixing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.7, pp. 171–172; §6.4, Problem 6.10, pp. 207–208. Vadhan defines collision
probability and gives a uniform additive mask in a secrecy exercise. This result treats a general
Latin table and two independent nonuniform inputs; it does not claim uniform output.
-/

@[expose] public section
namespace MathlibExt.Probability.LatinMixerCollisionLoss
open Finset
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **Mixed output mass of a finite table.** Sum product input masses over cells with
the indicated output symbol. This describes independent draws. A Latin table means that
each fixed row and each fixed column enumerates the output alphabet exactly once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.7, pp. 171–172; §6.4, Problem 6.10, pp. 207–208. The source discusses
extraction and additive masking. This cell formula does not require the table to be a group
operation. -/
noncomputable def mix (T : A → A → A) (p q : A → ℝ) (z : A) :=
  ∑ x,∑ y,if T x y=z then p x*q y else 0

omit [DecidableEq A] in
private theorem loss (p q : A → ℝ) (row : A → Equiv.Perm A) (nn : ∀ x, 0 ≤ p x)
    (norm : ∑ x, p x = 1) :
    let v := fun x z ↦ q ((row x).symm z); let m := fun z ↦ ∑ x,p x*v x z
    (∑ z,(q z)^2)-(∑ z,(m z)^2)=(∑ x,p x*∑ z,(v x z-m z)^2) ∧
      ( (∑ z,(q z)^2)=(∑ z,(m z)^2) ↔ ∀ x y z,0 < p x → 0 < p y → v x z=v y z) := by
  classical
  intro v m
  have marginal z : (∑ x,p x*(v x z-m z)^2)=(∑ x,p x*(v x z)^2)-(m z)^2 := by
    have pt x : p x*(v x z-m z)^2=p x*(v x z)^2-2*m z*(p x*v x z)+p x*(m z)^2 := by ring
    simp_rw [pt,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,norm]; dsimp [m]; ring
  have push x : (∑ z,(v x z)^2)=∑ z,(q z)^2 := Equiv.sum_comp (row x).symm (fun z ↦ (q z)^2)
  have eq : (∑ z,(q z)^2)-(∑ z,(m z)^2)=(∑ x,p x*∑ z,(v x z-m z)^2) := by
    symm; simp_rw [mul_sum]; rw [sum_comm]; simp_rw [marginal,sum_sub_distrib]; congr 1
    rw [sum_comm]; simp_rw [← mul_sum,push]; rw [← sum_mul,norm,one_mul]
  refine ⟨eq,?_⟩; constructor
  · intro equal x y z hx hy; rw [equal,sub_self] at eq
    have hit j (pos : 0 < p j) : v j z=m z := by
      have h := (sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_nonneg (nn k)
        (sum_nonneg (fun t _ ↦ sq_nonneg (v k t-m t))))).mp eq.symm j (mem_univ _)
      have term := (sum_eq_zero_iff_of_nonneg (fun t _ ↦ sq_nonneg (v j t-m t))).mp
        ((mul_eq_zero.mp h).resolve_left pos.ne') z (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp term)
    exact (hit x hx).trans (hit y hy).symm
  · intro flat; have zero j : p j*(∑ z,(v j z-m z)^2)=0 := by
      by_cases pj : p j=0; · simp [pj]
      have same z : m z=v j z := by
        dsimp [m]; rw [← one_mul (v j z),← norm,sum_mul]; apply sum_congr rfl; intro i _
        by_cases pi : p i=0; · simp [pi]
        rw [flat i j z (lt_of_le_of_ne (nn i) (Ne.symm pi)) (lt_of_le_of_ne (nn j) (Ne.symm pj))]
      simp [same]
    simp_rw [zero,sum_const_zero] at eq; linarith

/-- **Two exact collision losses for a Latin mixer.** For two independent inputs on a
finite common alphabet with normalized nonnegative mass functions, mixing cannot increase
the collision probability of either input. For the right input the exact decrease is the
mean squared distance from each permuted right-input law to the output law, weighted by
the left-input mass; columns give the converse statement. Equality on either side requires
all active conditional laws on that side to coincide, not the two input laws themselves.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.7, pp. 171–172; §6.4, Problem 6.10, pp. 207–208. Vadhan defines collision
probability and considers uniform additive masks. The two finite deficit identities and equality
conditions here allow arbitrary Latin tables and nonuniform sources. -/
theorem collisions (p q : A → ℝ) (np : ∀ x, 0 ≤ p x) (nq : ∀ y, 0 ≤ q y)
    (sp : ∑ x, p x = 1) (sq : ∑ y, q y = 1) (T : A → A → A) (R C : A → Equiv.Perm A)
    (rows : ∀ x y, R x y = T x y) (cols : ∀ x y, C y x = T x y) :
    let m := mix T p q; let col := fun f : A → ℝ ↦ ∑ z,(f z)^2
    let matchRows := fun (w : A → ℝ) (v : A → A → ℝ) ↦ ∀ x y z,0 < w x → 0 < w y → v x z=v y z
    let L := fun x z ↦ q ((R x).symm z); let K := fun y z ↦ p ((C y).symm z)
    col q-col m=(∑ x,p x*∑ z,(L x z-m z)^2) ∧ col p-col m=(∑ y,q y*∑ z,(K y z-m z)^2) ∧
      (col q=col m ↔ matchRows p L) ∧ (col p=col m ↔ matchRows q K) := by
  classical
  intro m col matchRows L K
  have r z : m z=∑ x,p x*L x z := by
    unfold m mix; apply sum_congr rfl; intro x _
    simp_rw [← rows,← (R x).eq_symm_apply]; simp [L]
  have c z : m z=∑ y,q y*K y z := by
    unfold m mix; rw [sum_comm]; apply sum_congr rfl; intro y _
    simp_rw [← cols,← (C y).eq_symm_apply]; simp [K,mul_comm]
  have l := loss p q R np sp; have k := loss q p C nq sq
  exact ⟨by simpa only [col,r,L] using l.1,by simpa only [col,c,K] using k.1,
    by simpa only [col,r,matchRows,L] using l.2,by simpa only [col,c,matchRows,K] using k.2⟩

end MathlibExt.Probability.LatinMixerCollisionLoss
