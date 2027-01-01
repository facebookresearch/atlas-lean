/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Multiplicative model with values among the fourth roots of unity

Assign an independent uniform fourth root of unity to each prime in a finite set and use
one at all other primes. The average of a value times the conjugate of another is always
zero or one, and it is one for identical indices. This permits extra coincidences of
exponents modulo four in upper bounds for polynomials with nonnegative coefficients.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex Finset
open scoped ComplexConjugate BigOperators

/-- The average of a product of functions of separate coordinates on a finite power of a
finite type factors as a product of averages for values in a characteristic-zero semifield.
This follows from `Fintype.prod_sum` and `Fintype.card_fun`. -/
theorem expect_prod_coords {ι η K : Type*} [Fintype ι] [DecidableEq ι] [Fintype η]
    [Semifield K] [CharZero K] (f : ι → η → K) :
    𝔼 w : ι → η, ∏ i, f i (w i) = ∏ i, 𝔼 u, f i u := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow, Fintype.prod_sum]

variable {P : Finset ℕ}

/-- The completely multiplicative phase on positive integers determined by the values
`I ^ (w p).val` on the primes in `P` and one at the remaining primes. At zero it is one. -/
noncomputable def rootPhase (n : ℕ) (w : P → Fin 4) : ℂ :=
  ∏ p : P, (I ^ (w p).val) ^ n.factorization p

/-- The phase of a product of positive integers is the product of their phases by
`Nat.factorization_mul`. -/
theorem rootPhase_mul {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (w : P → Fin 4) :
    rootPhase (n * k) w = rootPhase n w * rootPhase k w := by
  simp [rootPhase, Nat.factorization_mul hn.ne' hk.ne', pow_add, prod_mul_distrib]

/-- The phase has norm one by `Complex.norm_I`. -/
@[simp] theorem norm_rootPhase (n : ℕ) (w : P → Fin 4) : ‖rootPhase n w‖ = 1 := by
  simp [rootPhase, norm_prod]

/-- At a prime in the coordinate set, `Nat.Prime.factorization` reduces the phase to
the fourth root on that coordinate. -/
theorem rootPhase_prime {p : ℕ} (hp : p.Prime) (h : p ∈ P) (w : P → Fin 4) :
    rootPhase p w = I ^ (w ⟨p, h⟩).val := by
  rw [rootPhase, hp.factorization, prod_eq_single (⟨p, h⟩ : P)]
  · simp
  · intro q _ hq
    have : p ≠ (q : ℕ) := fun e => hq (Subtype.ext e.symm)
    simp [this]
  · simp

private lemma root_average (a b : ℕ) :
    (𝔼 x : Fin 4, (I ^ x.val) ^ a * conj ((I ^ x.val) ^ b)) = 0 ∨
      (𝔼 x : Fin 4, (I ^ x.val) ^ a * conj ((I ^ x.val) ^ b)) = 1 := by
  have h (x : Fin 4) (n : ℕ) : (I ^ x.val) ^ n = (I ^ (n % 4)) ^ x.val := by
    rw [← I_pow_eq_pow_mod, ← pow_mul, ← pow_mul, mul_comm]
  simp only [h, Fintype.expect_eq_sum_div_card, Fin.sum_univ_four, Fintype.card_fin]
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  have hb := Nat.mod_lt b (by decide : 0 < 4)
  generalize a % 4 = i at ha ⊢
  generalize b % 4 = j at hb ⊢
  interval_cases i <;> interval_cases j <;>
    norm_num [pow_succ, conj_I, I_mul_I]

/-- The real part of the correlation of any two phases has nonnegative average.
In particular the extra coincidences of exponents modulo four cost no cancellation. -/
theorem rootPhase_nonneg (P : Finset ℕ) (n k : ℕ) :
    0 ≤ 𝔼 w : P → Fin 4, (rootPhase n w * conj (rootPhase k w)).re := by
  have e := expect_prod_coords (ι := P) (η := Fin 4) fun p x =>
    (I ^ x.val) ^ n.factorization p * conj ((I ^ x.val) ^ k.factorization p)
  simp only [prod_mul_distrib, ← map_prod] at e
  have h : (∏ p : P, 𝔼 x : Fin 4, (I ^ x.val) ^ n.factorization p *
      conj ((I ^ x.val) ^ k.factorization p)) = 0 ∨
      (∏ p : P, 𝔼 x : Fin 4, (I ^ x.val) ^ n.factorization p *
      conj ((I ^ x.val) ^ k.factorization p)) = 1 := by
    rw [prod_eq_zero_iff]
    by_cases h : ∃ p : P, p ∈ univ ∧ (𝔼 x : Fin 4, (I ^ x.val) ^ n.factorization p *
        conj ((I ^ x.val) ^ k.factorization p)) = 0
    · exact .inl h
    · exact .inr (prod_eq_one fun p hp => (root_average _ _).resolve_left
        fun he => h ⟨p, hp, he⟩)
  rw [← e] at h
  rw [Fintype.expect_eq_sum_div_card] at h ⊢
  rw [← re_sum, ← div_natCast_re]
  unfold rootPhase
  rcases h with h|h <;> rw [h] <;> simp

end MathlibExt.NumberTheory.ShiftedZetaMoments
