/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Blind background separation from repeated count measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent oracle samples, p. 24; §2.2.3, repetition, pp. 22–23. Vadhan uses independent
samples and repetitions. Polynomial feasibility and uniqueness criteria for two batch sizes with a
common additive background are proved here; no stochastic experiment is formalized.
-/

@[expose] public section
namespace MathlibExt.Probability.TwoBatchBackgroundSeparation
open Polynomial

/-- **Finite count-law polynomial.** Coefficients are atom masses at the nonnegative
integers; evaluation at one is the total mass. Finite support is built into the polynomial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent oracle samples, p. 24; §2.2.3, repetition, pp. 22–23. Vadhan uses finite
random variables. This representation for sums of independent counts is defined here. -/
def Law (P : ℝ[X]) := (∀ k,0≤P.coeff k) ∧ P.eval 1=1

/-- **Feasibility test for increments and a common background at two batch sizes.** Observe the
laws of a background count plus $n$ iid increments and of the same background law plus $n+d$ iid
increments, with independent summands. A representation exists exactly when the smaller-batch
polynomial divides the larger one, their quotient is the $d$th power of a count law, and division
by the $n$th power of that law leaves a count law with zero remainder. For positive $d$ the
following uniqueness theorem identifies both laws. Point masses and gaps in support are allowed,
and $n$ may be zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent oracle samples, p. 24; §2.2.3, repetition, pp. 22–23. Vadhan discusses
independent repetitions and sums of observations. This polynomial feasibility criterion with an
unknown common additive background is proved here. -/
theorem separate (A B : ℝ[X]) (ha : Law A) (n d : ℕ) :
    let fits := fun (P C : ℝ[X]) ↦ Law P ∧ Law C ∧ A=C*P^n ∧ B=C*P^(n + d)
    (∃ P C,fits P C) ↔ ∃ P : ℝ[X],Law P ∧ A ∣ B ∧ P^d=B/A ∧ P^n ∣ A ∧ Law (A/P^n) := by
  intro fits; have nz {P : ℝ[X]} (ok : Law P) : P≠0 := by rintro rfl; simp [Law] at ok
  constructor
  · rintro ⟨P,C,law,clean,one,two⟩; have eq : B=A*P^d := by rw [one,two,pow_add,mul_assoc]
    refine ⟨P,law,⟨_,eq⟩,?_,⟨C,by rw [one,mul_comm]⟩,?_⟩
    · apply mul_left_cancel₀ (nz ha); rw [EuclideanDomain.mul_div_cancel' (nz ha) ⟨_,eq⟩,eq]
    · have dA : P^n ∣ A := ⟨C,by rw [one,mul_comm]⟩
      have recover : A/P^n=C := by
        apply mul_left_cancel₀ (pow_ne_zero n (nz law))
        rw [EuclideanDomain.mul_div_cancel' (pow_ne_zero n (nz law)) dA,one,mul_comm]
      rwa [recover]
  · rintro ⟨P,law,dv,pow,base,clean⟩; refine ⟨P,A/P^n,law,clean,?_,?_⟩
    · rw [mul_comm,EuclideanDomain.mul_div_cancel' (pow_ne_zero n (nz law)) base]
    · rw [pow_add,← mul_assoc,mul_comm (A/P^n) _,
        EuclideanDomain.mul_div_cancel' (pow_ne_zero n (nz law)) base,
        pow,EuclideanDomain.mul_div_cancel' (nz ha) dv]

/-- **For two different batch sizes both laws are identified without choosing a polynomial root.**
Let the batch sizes be $n$ and $n+d$ with $d>0$. Two normalized nonnegative polynomial models
agreeing at both batch sizes have identical increment and background laws. No value of either
constant coefficient needs to be nonzero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent oracle samples, p. 24; §2.2.3, repetition, pp. 22–23. Vadhan considers sums
from independent samples. This uniqueness statement for the polynomial models is proved here. -/
theorem unique (P Q C E : ℝ[X]) (p : Law P) (q : Law Q) (c : Law C) (n d : ℕ) (hd : 0 < d)
    (one : C * P ^ n = E * Q ^ n) (two : C * P ^ (n + d) = E * Q ^ (n + d)) : P=Q ∧ C=E := by
  have nz {P : ℝ[X]} (ok : Law P) : P≠0 := by rintro rfl; simp [Law] at ok
  have e : P^d=Q^d := by
    apply mul_left_cancel₀ (mul_ne_zero (nz c) (pow_ne_zero n (nz p)))
    simpa only [pow_add,← mul_assoc,← one] using two
  have nn {R : ℝ[X]} (ok : Law R) {x : ℝ} (hx : 0≤x) : 0≤R.eval x := by
    rw [eval_eq_sum_range]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ok.1 k) (pow_nonneg hx _)
  have eq := P.eq_of_infinite_eval_eq Q ((Set.Ici_infinite (0:ℝ)).mono (by
    intro x hx; have ev := congrArg (fun R : ℝ[X] ↦ R.eval x) e
    simp only [eval_pow] at ev; exact (pow_left_inj₀ (nn p hx) (nn q hx) hd.ne').mp ev))
  subst Q; exact ⟨rfl,mul_right_cancel₀ (pow_ne_zero n (nz p)) one⟩

end MathlibExt.Probability.TwoBatchBackgroundSeparation
