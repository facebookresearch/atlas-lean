/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import MathlibExt.NumberTheory.NumberField.PadicEmbedding
import MathlibExt.NumberTheory.Padics.PrimeDivisorsOfValues

/-! Tests for prime avoidance for polynomial values, p-adic roots and p-adic embeddings. -/

open Polynomial

example : ∃ (p : ℕ) (x : ℤ), p.Prime ∧ ¬ (p : ℤ) ∣ 10 ∧ (p : ℤ) ∣ x ^ 2 + 1 := by
  have hdeg : ((X : Polynomial ℤ) ^ 2 + 1).natDegree ≠ 0 := by simp
  obtain ⟨p, x, hp, hpD, hx⟩ :=
    ((X : Polynomial ℤ) ^ 2 + 1).exists_prime_dvd_eval_avoiding hdeg (2 * 5) (by decide)
  exact ⟨p, x, hp, hpD, by simpa using hx⟩

example : (13 : ℕ).Prime ∧ ¬ (13 : ℤ) ∣ 2 * 5 ∧ (13 : ℤ) ∣ (5 : ℤ) ^ 2 + 1 := by
  decide

example : ¬ ∃ (p : ℕ) (x : ℤ), p.Prime ∧ ¬ (p : ℤ) ∣ 10 ∧
    (p : ℤ) ∣ (C (5 : ℤ)).eval x := by
  rintro ⟨p, x, _, hp, hx⟩
  exact hp (dvd_trans (by simpa only [eval_C] using hx) (by decide : (5 : ℤ) ∣ 10))

example : ∃ (p : ℕ) (hp : p.Prime), ¬ (p : ℤ) ∣ 10 ∧
    letI : Fact p.Prime := ⟨hp⟩
    ∃ z : ℤ_[p], z ^ 2 + 1 = 0 := by
  have hdeg : ((X : Polynomial ℤ) ^ 2 + 1).natDegree ≠ 0 := by simp
  have hsep := separable_X_pow_sub_C (n := 2) (-1 : ℚ) (by decide) (by decide)
  have hsep' : (((X : Polynomial ℤ) ^ 2 + 1).map (algebraMap ℤ ℚ)).Separable := by
    simpa using hsep
  obtain ⟨p, hp, hpD, z, hz⟩ :=
    ((X : Polynomial ℤ) ^ 2 + 1).exists_padicInt_root_avoiding hdeg hsep' 10 (by decide)
  exact ⟨p, hp, hpD, z, by simpa using hz⟩

example : ∃ (p : ℕ) (hp : p.Prime), ¬ (p : ℤ) ∣ 10 ∧
    letI : Fact p.Prime := ⟨hp⟩
    ∃ e : AdjoinRoot ((X : Polynomial ℚ) ^ 2 + 1) →+* ℚ_[p],
      e (AdjoinRoot.root _) ^ 2 + 1 = 0 := by
  let f : Polynomial ℚ := X ^ 2 + 1
  have hf : Irreducible f := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · simp [f]
    · intro x hx
      have he : x ^ 2 + 1 = 0 := by simpa [f, IsRoot.def] using hx
      nlinarith [sq_nonneg x]
  let : Fact (Irreducible f) := ⟨hf⟩
  let : NumberField (AdjoinRoot f) :=
    { to_charZero := inferInstance
      to_finiteDimensional := (AdjoinRoot.powerBasis hf.ne_zero).finite }
  obtain ⟨p, hp, hpD, ⟨e⟩⟩ := NumberField.exists_padic_embedding_avoiding (AdjoinRoot f) 10 (by decide)
  have hr := (AdjoinRoot.aeval_eq (f := f) f).trans (AdjoinRoot.mk_self (f := f))
  have hr' : (AdjoinRoot.root f) ^ 2 + 1 = 0 := by
    change aeval (AdjoinRoot.root f) ((X : Polynomial ℚ) ^ 2 + 1) = 0 at hr
    simpa only [map_add, map_pow, aeval_X, map_one] using hr
  exact ⟨p, hp, hpD, e, by simpa using congrArg e hr'⟩
