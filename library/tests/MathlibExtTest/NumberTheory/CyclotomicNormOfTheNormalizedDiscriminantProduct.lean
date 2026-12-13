/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclotomicNormOfTheNormalizedDiscriminantProduct

import Mathlib

open Finset ArithmeticFunction

example {A : Type*} [CommRing A] [Algebra ℂ A] (x : A) (hx : x ^ 25 = 0) (ζ : ℂ)
    (hz : IsPrimitiveRoot ζ 12) :
    let D (y : A) := ∏ i ∈ Icc 1 24, (1 - y ^ i) ^ 24
    (∏ j ∈ range 12, D (algebraMap ℂ A (ζ ^ j) * x)) = 1 - 672 * x ^ 12 + 225072 * x ^ 24 := by
  classical
  intro D
  obtain ⟨U, hu, h⟩ := MetaMathlibExt.cyclotomic_norm_of_the_normalized_discriminant_product
    24 12 (by decide) ζ hz x hx
  change (∏ j ∈ range 12, D _) = _ at h
  let z := x ^ 12
  have nil : z ^ 3 = 0 := by
    change (x ^ 12) ^ 3 = 0
    rw [← pow_mul]; exact pow_eq_zero_of_le (by decide) hx
  have sq : x ^ 24 = z ^ 2 := (pow_mul x 12 2)
  have at12 : (U 12 : A) = (1 - z) ^ 24 * (1 - z ^ 2) ^ 24 := by
    rw [hu _ (by decide)]
    change (∏ i ∈ Icc 1 24, (1 - z ^ i) ^ 24) = _
    rw [← prod_subset (s₁ := {1,2}) (by decide : ({1,2} : Finset ℕ) ⊆ Icc 1 24) (by
      intro i hi hn; simp only [mem_insert, mem_singleton] at hn
      simp [pow_eq_zero_of_le (by have := (mem_Icc.mp hi).1; omega : 3 ≤ i) nil])]
    simp
  have at24 : (U 24 : A) = (1 - z ^ 2) ^ 24 := by
    rw [hu _ (by decide)]; dsimp only
    rw [Finset.prod_eq_single 1]
    · simp [sq]
    · intro i hi hn; rw [← pow_mul]
      simp [pow_eq_zero_of_le (by have := (mem_Icc.mp hi).1; omega : 25 ≤ 24 * i) hx]
    · simp
  have large (d : ℕ) (hd : 24 < d) : U d = 1 := by
    apply Units.ext; rw [hu _ (by omega),pow_eq_zero_of_le hd hx]
    exact prod_eq_one fun i hi ↦ by simp [(Nat.ne_of_gt (mem_Icc.mp hi).1)]
  have ds : Nat.divisors 12 = {1,2,3,4,6,12} := by decide +kernel
  let ex (d : ℕ) := moebius d * ((∑ g ∈ (12/d).divisors, g : ℕ) : ℤ)
  have vals : (ex 1, ex 2, ex 3, ex 4, ex 6, ex 12) = (28, -12, -7, 0, 3, 0) := by decide +kernel
  have w : (∏ d ∈ Nat.divisors 12, (U (12*d)) ^ ex d) = U 12 ^ (28:ℕ) / U 24 ^ (12:ℕ) := by
    rw [ds]; simp only [Prod.mk.injEq] at vals
    obtain ⟨a,b,c,d,e,f⟩ := vals
    norm_num [a,b,c,d,e,f,large 36 (by decide),large 72 (by decide),div_eq_mul_inv]
  rw [h]; change ((∏ d ∈ Nat.divisors 12, U (12*d) ^ ex d : Aˣ) : A) = _
  rw [w]; let den := U 24 ^ (12:ℕ)
  apply den.isUnit.mul_right_cancel
  change ((U 12 ^ (28:ℕ) / den : Aˣ) : A) * den = _
  rw [← Units.val_mul,div_mul_cancel]
  simp only [den,Units.val_pow_eq_pow_val,at12,at24,mul_pow,← pow_mul,sq]
  have expansion (y : A) (h3 : y ^ 3 = 0) (n : ℕ) :
      (1-y)^n = 1 - n*y + (n.choose 2 : A)*y^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Nat.choose_succ_succ]
      simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
      linear_combination -(n.choose 2 : A) * h3
  have yy : (z^2)^3=0 := by rw [←pow_mul]; exact pow_eq_zero_of_le (by decide) nil
  have y4 : (z^2)^2=0 := by rw [←pow_mul]; exact pow_eq_zero_of_le (by decide) nil
  change (1-z)^(672 : ℕ) * (1-z^2)^(672 : ℕ) = (1-672*z+225072*z^2)*(1-z^2)^(288 : ℕ)
  rw [expansion z nil,expansion (z^2) yy,expansion (z^2) yy,y4]
  rw [show Nat.choose 672 2 = 225456 by decide +kernel]
  push_cast
  ring_nf
  simp [nil,show z ^ 4 = 0 from pow_eq_zero_of_le (by decide) nil]
