/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Nat.Factorial.Basic
import MathlibExt.Combinatorics.Enumerative.HypergeometricTerm

/-! # Tests for hypergeometric terms and similarity -/

open Polynomial MetaMathlibExt

example : IsHypergeometricTerm (fun k : Set.Ici (0 : ℤ) ↦ (k.val.toNat.factorial : ℚ)) := by
  refine ⟨X + 1, 1, one_ne_zero, ⟨0, Set.self_mem_Ici⟩, ?_⟩
  intro k _
  have hk : 0 ≤ k.val := k.property
  have hs : (k.val + 1).toNat = k.val.toNat + 1 := by omega
  have hc : (k.val.toNat : ℚ) = (k.val : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]
  simp [hs, Nat.factorial_succ, hc]

example : IsHypergeometricTerm (fun k : Set.Ici (0 : ℤ) ↦ (2 : ℚ) ^ k.val.toNat) := by
  refine ⟨C 2, 1, one_ne_zero, ⟨0, Set.self_mem_Ici⟩, ?_⟩
  intro k _
  have hk : 0 ≤ k.val := k.property
  have hs : (k.val + 1).toNat = k.val.toNat + 1 := by omega
  simp [hs, pow_succ']

example (k₀ : ℤ) : IsHypergeometricTerm (0 : Set.Ici k₀ → ℚ) :=
  IsHypergeometricTerm.zero

-- A nonzero term can have a zero tail, where the consecutive quotient is undefined.
example : IsHypergeometricTerm (fun k : Set.Ici (0 : ℤ) ↦ if k.val = 0 then (1 : ℚ) else 0) := by
  refine ⟨0, 1, one_ne_zero, ⟨0, Set.self_mem_Ici⟩, ?_⟩
  intro k _
  have hk : 0 ≤ k.val := k.property
  have hs : k.val + 1 ≠ 0 := by omega
  simp [hs]

example {K : Type*} [Field K] [CharZero K] {k₀ : ℤ} {t : Set.Ici k₀ → K}
    (ht : IsHypergeometricTerm t) (hne : t ≠ 0) : IsHypergeometricTerm.Similar t t := by
  refine ⟨ht, ht, hne, hne, 1, one_ne_zero, k₀, ?_⟩
  intro k _ _ _ _
  simp

example (k₀ : ℤ) (t : Set.Ici k₀ → ℚ) :
    ¬ IsHypergeometricTerm.Similar t (0 : Set.Ici k₀ → ℚ) := by
  rintro ⟨_, _, _, h, _⟩
  exact h rfl

-- Compare 1 and k using 1/X. The latter sequence starts before the pole at zero,
-- and its recurrence with denominator X is required only from k = 1 onwards.
example : IsHypergeometricTerm.Similar (1 : Set.Ici (0 : ℤ) → ℚ)
    (fun k : Set.Ici (-1 : ℤ) ↦ (k.val : ℚ)) := by
  refine ⟨?_, ?_, ?_, ?_, RatFunc.X⁻¹, inv_ne_zero RatFunc.X_ne_zero, 0, ?_⟩
  · refine ⟨1, 1, one_ne_zero, ⟨0, Set.self_mem_Ici⟩, ?_⟩
    intro k _
    simp
  · refine ⟨X + 1, X, X_ne_zero, ⟨1, by decide⟩, ?_⟩
    intro k hk
    change 1 ≤ k.val at hk
    have h : k.val ≠ 0 := ne_of_gt (lt_of_lt_of_le Int.zero_lt_one hk)
    simp [h, mul_comm]
  · intro h
    simpa using congrFun h ⟨0, Set.self_mem_Ici⟩
  · intro h
    simpa using congrFun h ⟨1, by decide⟩
  · intro k _ _ _ hd
    have h := RatFunc.eval_mul (RingHom.id ℚ) (k : ℚ) (x := RatFunc.X⁻¹) (y := RatFunc.X)
      hd (by simp)
    have hx : (RatFunc.X : RatFunc ℚ)⁻¹ * RatFunc.X = 1 := inv_mul_cancel₀ RatFunc.X_ne_zero
    rw [hx] at h
    simpa using h
