/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.SignCharacter
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Coefficients of products of real character series

The convolution with the constant-one sequence vanishes at prime powers of
odd exponent when the prime has value minus one. Twisting this identity by a
second sign character controls the convolution of four sequences.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.BoundedTernary.SignCharacter

open Finset ArithmeticFunction

variable (ψ φ θ : SignCharacter)

/-- The character as a real arithmetic function, zero at zero. -/
noncomputable def seq : ArithmeticFunction ℝ := toArithmeticFunction ψ.value

/-- The Dirichlet convolution of the constant-one sequence on positive integers
with the character. -/
noncomputable def coeff : ArithmeticFunction ℝ := (↑zeta : ArithmeticFunction ℝ) * ψ.seq

/-- The arithmetic function agrees with the sign character on all naturals. -/
theorem seq_apply (m : ℕ) : ψ.seq m = ψ.value m := by
  by_cases h : m = 0
  · subst m
    have hq : ψ.q ≠ 1 := fun h => ψ.ne (ψ.χ.level_one' h)
    simp [value, ψ.χ.map_zero' hq]
  simp [seq, toArithmeticFunction, h]

/-- The sign character gives a multiplicative arithmetic function. -/
theorem seq_mul : ψ.seq.IsMultiplicative := by
  simp only [IsMultiplicative, seq_apply, value_one, value_mul, implies_true, and_self]

/-- Its convolution with the constant-one sequence is multiplicative. -/
theorem coeff_mul : ψ.coeff.IsMultiplicative := isMultiplicative_zeta.natCast.mul ψ.seq_mul

/-- The coefficients are nonnegative by `DirichletCharacter.zetaMul_nonneg`
applied to the complex character with square one. -/
theorem coeff_nonneg (m : ℕ) : 0 ≤ ψ.coeff m := by
  have h : (ψ.coeff m : ℂ) = ψ.χ.zetaMul m := by
    rw [coeff, coe_zeta_mul_apply, Complex.ofReal_sum,
      DirichletCharacter.zetaMul, coe_zeta_mul_apply]
    refine sum_congr rfl fun d hd => ?_
    rw [seq_apply, coe_value]
    exact ψ.χ.apply_eq_toArithmeticFunction_apply (Nat.pos_of_mem_divisors hd).ne'
  have h' := (Complex.nonneg_iff.mp
    (DirichletCharacter.zetaMul_nonneg ψ.quad.sq_eq_one m)).1
  rwa [← h, Complex.ofReal_re] at h'

/-- Each coefficient is bounded above by the divisor count. -/
theorem coeff_le (m : ℕ) : ψ.coeff m ≤ (m.divisors.card : ℝ) := by
  rw [coeff, coe_zeta_mul_apply]
  simpa using sum_le_sum (s := m.divisors) fun d _ =>
    (show ψ.seq d ≤ 1 by rw [seq_apply]; exact (le_abs_self _).trans (ψ.abs_value _))

private lemma value_pow (p e : ℕ) : ψ.value (p ^ e) = ψ.value p ^ e := by
  induction e with
  | zero => simp [value_one]
  | succ e ih => rw [pow_succ, ψ.value_mul, ih, pow_succ]

private lemma vanish {p e : ℕ} (hp : p.Prime) (he : Odd e) (h : ψ.value p = -1) :
    ψ.coeff (p ^ e) = 0 := by
  rw [coeff, coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  simp_rw [ψ.seq_apply, ψ.value_pow, h, neg_one_geom_sum]
  obtain ⟨k, hk⟩ := he
  rw [ite_eq_left (show Even (e + 1) from ⟨k+1, by omega⟩)]

/-- If `m ≠ 0` and the coefficient at `m` is nonzero, then at every prime dividing
`m` to odd order the character value differs from minus one. -/
theorem ne_neg_one {p m : ℕ} (hm : m ≠ 0) (hc : ψ.coeff m ≠ 0) (hp : p.Prime)
    (he : Odd (m.factorization p)) : ψ.value p ≠ -1 := by
  intro h
  rw [ψ.coeff_mul.multiplicative_factorization _ hm, Finsupp.prod] at hc
  have hs : p ∈ m.factorization.support :=
    Finsupp.mem_support_iff.mpr (by obtain ⟨a, ha⟩ := he; omega)
  exact hc (prod_eq_zero hs (ψ.vanish hp he h))

private lemma twist (h : ∀ m, θ.value m = ψ.value m * φ.value m) (m : ℕ) :
    (φ.seq * θ.seq) m = φ.value m * ψ.coeff m := by
  rw [coeff, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, mul_sum]
  apply sum_congr rfl
  intro z hz
  have h₁ := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hz
  have h₂ : φ.value m = φ.value z.1 * φ.value z.2 := by
    rw [← φ.value_mul, (Nat.mem_divisorsAntidiagonal.mp hz).1]
  rw [seq_apply, seq_apply, seq_apply, h, h₂]
  simp [zeta_apply, h₁]
  ring

private lemma paired {p : ℕ} (hp : p.Prime)
    (h : ∀ m, θ.value m = ψ.value m * φ.value m)
    (hs : 0 ≤ φ.value p ∨ ψ.value p = -1) (e : ℕ) :
    0 ≤ (ψ.coeff * (φ.seq * θ.seq)) (p ^ e) := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_nonneg fun z hz => mul_nonneg (ψ.coeff_nonneg _) ?_
  rw [twist ψ φ θ h]
  have h₁ := Nat.snd_mem_divisors_of_mem_antidiagonal hz
  rw [Nat.divisors_prime_pow hp, mem_map] at h₁
  obtain ⟨k, _, hk⟩ := h₁
  change p ^ k = z.2 at hk
  rw [← hk, value_pow]
  rcases hs with ha | ha
  · exact mul_nonneg (pow_nonneg ha _) (ψ.coeff_nonneg _)
  rcases Nat.even_or_odd k with he | he
  · exact mul_nonneg (he.pow_nonneg _) (ψ.coeff_nonneg _)
  · rw [ψ.vanish hp he ha, mul_zero]

/-- If `θ` equals the pointwise product of `ψ` and `φ`, then the Dirichlet convolution
of the constant-one sequence with these three characters has nonnegative values. -/
theorem four_nonneg (h : ∀ m, θ.value m = ψ.value m * φ.value m) (m : ℕ) :
    0 ≤ (ψ.coeff * φ.seq * θ.seq) m := by
  by_cases hm : m = 0
  · simp [hm]
  rw [((ψ.coeff_mul.mul φ.seq_mul).mul θ.seq_mul).multiplicative_factorization _ hm,
    Finsupp.prod]
  refine prod_nonneg fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  by_cases hs : 0 ≤ φ.value p ∨ ψ.value p = -1
  · rw [mul_assoc]
    exact paired ψ φ θ hpr h hs _
  have h' (i) := (h i).trans (mul_comm _ _)
  have he : ψ.coeff * φ.seq * θ.seq = φ.coeff * (ψ.seq * θ.seq) := by unfold coeff; ac_rfl
  rw [he]
  apply paired φ ψ θ hpr h'
  rcases φ.values p with h₁ | h₁ | h₁ <;> simp_all

end MathlibExt.NumberTheory.BoundedTernary.SignCharacter
