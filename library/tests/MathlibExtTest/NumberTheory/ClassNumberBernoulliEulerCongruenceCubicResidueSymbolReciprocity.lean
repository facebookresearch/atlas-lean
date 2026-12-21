/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceCubicResidueSymbolReciprocity

open NumberField MetaMathlibExt

/-- A primary prime pair cannot give two different cube roots in the Euler congruences. -/
example (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    (ζ : 𝓞 K) (hζ : IsPrimitiveRoot ζ 3) (a b : 𝓞 K)
    (ha : Prime a) (hb : Prime b) (ha₃ : (3 : 𝓞 K) ∣ a - 1) (hb₃ : (3 : 𝓞 K) ∣ b - 1)
    (hab : b ∣ a ^ (((Algebra.norm ℤ b).natAbs - 1) / 3) - ζ) :
    ¬ a ∣ b ^ (((Algebra.norm ℤ a).natAbs - 1) / 3) - ζ ^ 2 := by
  intro hba
  have h := cubicResidueSymbol_reciprocity K ζ hζ a b ha hb ha₃ hb₃ ζ (ζ ^ 2)
    (by simp) (by simp) hab hba
  have h' : 1 = 2 := hζ.pow_inj (by decide) (by decide) (by simpa using h)
  omega

/-- A unit cubic symbol on one side rules out a primitive cube root on the other. -/
example (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    (ζ : 𝓞 K) (hζ : IsPrimitiveRoot ζ 3) (a b : 𝓞 K)
    (ha : Prime a) (hb : Prime b) (ha₃ : (3 : 𝓞 K) ∣ a - 1) (hb₃ : (3 : 𝓞 K) ∣ b - 1)
    (hab : b ∣ a ^ (((Algebra.norm ℤ b).natAbs - 1) / 3) - 1) :
    ¬ a ∣ b ^ (((Algebra.norm ℤ a).natAbs - 1) / 3) - ζ := by
  intro hba
  exact hζ.ne_one (by decide) (cubicResidueSymbol_reciprocity K ζ hζ a b ha hb ha₃ hb₃
    1 ζ (by simp) (by simp) hab hba).symm

section EisensteinPrimes

local notation "E" => CyclotomicField 3 ℚ
local instance : IsCyclotomicExtension {3} ℚ E :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

private noncomputable def eta : 𝓞 E :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ E).toInteger

local notation "η" => eta

private lemma eta_primitive : IsPrimitiveRoot η 3 :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ E).toInteger_isPrimitiveRoot

private lemma eta_relation : η ^ 2 + η + 1 = 0 := by
  have h : (η - 1) * (η ^ 2 + η + 1) = 0 := by
    linear_combination eta_primitive.pow_eq_one
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (eta_primitive.ne_one (by decide)))

private lemma norm_primary_pair (t : ℤ) (n : ℕ) (hn : 1 - t + t ^ 2 = (n : ℤ)) :
    (Algebra.norm ℤ (1 + (t : 𝓞 E) * η)).natAbs = n ∧
      (Algebra.norm ℤ (1 + (t : 𝓞 E) * η ^ 2)).natAbs = n := by
  let σ : E ≃ₐ[ℚ] E := (IsCyclotomicExtension.autEquivPow E
    (Polynomial.cyclotomic.irreducible_rat (n := 3) (by decide))).symm (-1)
  have hσ : σ (η : E) = (η : E) ^ 2 := by
    have h := (IsCyclotomicExtension.zeta_spec 3 ℚ E).pow_eq_one
    change σ (IsCyclotomicExtension.zeta 3 ℚ E) = _
    rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one E
      (Polynomial.cyclotomic.irreducible_rat (by decide)) _ h]
    dsimp only [σ]
    rw [MulEquiv.apply_symm_apply]
    rfl
  let a : 𝓞 E := 1 + (t : 𝓞 E) * η
  let b : 𝓞 E := 1 + (t : 𝓞 E) * η ^ 2
  have hab : σ (a : E) = (b : E) := by
    simp only [a, b, map_add, map_one, map_mul, map_intCast, map_pow, hσ]
  have hnorm : Algebra.norm ℤ b = Algebra.norm ℤ a := by
    apply (Int.cast_injective (α := ℚ))
    rw [Algebra.coe_norm_int, Algebra.coe_norm_int, ← hab, Algebra.norm_eq_of_algEquiv]
  have hprod : a * b = (n : 𝓞 E) := by
    have hc := congrArg (fun x : ℤ ↦ (x : 𝓞 E)) hn
    push_cast at hc
    dsimp only [a, b]
    linear_combination (t : 𝓞 E) * eta_relation + (t : 𝓞 E) ^ 2 * eta_primitive.pow_eq_one + hc
  have hdegree : Module.finrank ℤ (𝓞 E) = 2 := by
    rw [RingOfIntegers.rank, IsCyclotomicExtension.finrank (n := 3) E
      (Polynomial.cyclotomic.irreducible_rat (by decide))]
    decide
  have h := congrArg (Algebra.norm ℤ) hprod
  rw [map_mul, hnorm, ← pow_two, Algebra.norm_natCast, hdegree] at h
  have h' : (Algebra.norm ℤ a).natAbs = n :=
    Nat.pow_left_injective (by decide : 2 ≠ 0) (by
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs h)
  exact ⟨h', hnorm ▸ h'⟩

private lemma prime_of_prime_norm {a : 𝓞 E} {p : ℕ} (hp : p.Prime)
    (h : (Algebra.norm ℤ a).natAbs = p) : Prime a :=
  Ideal.prime_of_irreducible_absNorm_span (by
    rw [Ideal.absNorm_span_singleton, h, Nat.irreducible_iff_prime]
    exact Nat.prime_iff.mp hp)

/-- The primary primes of norms 7 and 13 give the nontrivial symbol `η ^ 2`. -/
example (ω : 𝓞 E) (hω : ω ∈ ({1, η, η ^ 2} : Set (𝓞 E)))
    (h : (1 + 3 * η) ∣ (1 - 3 * η) ^ 2 - ω) : ω = η ^ 2 := by
  have ha := (norm_primary_pair 3 7 (by decide)).1
  have hb := (norm_primary_pair (-3) 13 (by decide)).1
  push_cast at ha hb
  rw [neg_mul, ← sub_eq_add_neg] at hb
  apply (cubicResidueSymbol_reciprocity E η eta_primitive (1 + 3 * η) (1 - 3 * η)
    (prime_of_prime_norm (by decide : Nat.Prime 7) ha)
    (prime_of_prime_norm (by decide : Nat.Prime 13) hb)
    ⟨η, by ring⟩ ⟨-η, by ring⟩ (η ^ 2) ω (by simp) hω ?_ ?_).symm
  · rw [hb]
    change (1 - 3 * η) ∣ (1 + 3 * η) ^ 4 - η ^ 2
    refine ⟨8 + 16 * η, ?_⟩
    linear_combination (81 * η ^ 2 + 27 * η - 7) * eta_relation
  · rwa [ha]

/-- The two conjugate primary primes of norm 7 give the symbol `1`. -/
example (ω : 𝓞 E) (hω : ω ∈ ({1, η, η ^ 2} : Set (𝓞 E)))
    (h : (1 + 3 * η) ∣ (1 + 3 * η ^ 2) ^ 2 - ω) : ω = 1 := by
  obtain ⟨ha, hb⟩ := norm_primary_pair 3 7 (by decide)
  push_cast at ha hb
  apply (cubicResidueSymbol_reciprocity E η eta_primitive (1 + 3 * η) (1 + 3 * η ^ 2)
    (prime_of_prime_norm (by decide : Nat.Prime 7) ha)
    (prime_of_prime_norm (by decide : Nat.Prime 7) hb)
    ⟨η, by ring⟩ ⟨η ^ 2, by ring⟩ 1 ω (by simp) hω ?_ ?_).symm
  · rw [hb]
    change (1 + 3 * η ^ 2) ∣ (1 + 3 * η) ^ 2 - 1
    have e : 1 + 3 * η = -1 - (1 + 3 * η ^ 2) := by linear_combination 3 * eta_relation
    refine ⟨(1 + 3 * η ^ 2) + 2, ?_⟩
    conv_lhs => rw [e]
    ring
  · rwa [ha]

end EisensteinPrimes
