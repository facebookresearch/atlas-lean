/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.HermitianEvaluationPoints
import Mathlib.FieldTheory.Finite.Extension

/-! # Hermitian fibers for base orders two and four -/

namespace FiniteField.HermitianEvaluationTests

open Module

private abbrev K := ZMod 2
private abbrev E := GaloisField 2 2
private lemma quadratic : finrank K E = 2 := GaloisField.finrank 2 (by decide)

-- All four abscissae support two ordinates, even though the trace of 1 vanishes.
example : (∀ x : E, Nat.card {y : E // y ^ 2 + y = x ^ 3} = 2) ∧
    Nat.card {p : E × E // p.2 ^ 2 + p.2 = p.1 ^ 3} = 8 := by
  obtain ⟨h, _, h'⟩ := hermitian_affine_grid K E quadratic
  simpa [K, Nat.card_zmod] using And.intro h h'

private lemma trace_one_zero : Algebra.trace K E 1 = 0 := by
  have h := Algebra.trace_algebraMap (S := E) (1 : K)
  rw [map_one, quadratic] at h
  exact h.trans (by decide)

-- A nonzero ordinate can have just one abscissa. An ordinate outside {0,1} has three here;
-- in fact, for a trace-one ordinate these abscissae are precisely the nonzero elements.
example : Nat.card {x : E // (1 : E) ^ 2 + 1 = x ^ 3} = 1 ∧
    ∃ y : E, y ≠ 0 ∧ y ≠ 1 ∧ Nat.card {x : E // y ^ 2 + y = x ^ 3} = 3 ∧
      ∀ x : E, y ^ 2 + y = x ^ 3 ↔ x ≠ 0 := by
  have hone := hermitian_horizontal_count K E quadratic 1
  refine ⟨by simpa only [Nat.card_zmod, trace_one_zero, ite_true] using hone, ?_⟩
  obtain ⟨y, hy⟩ := Algebra.trace_surjective K E 1
  have h0 : y ≠ 0 := fun h ↦ by simp [h] at hy
  have h1 : y ≠ 1 := fun h ↦ by simp [h, trace_one_zero] at hy
  refine ⟨y, h0, h1, ?_, ?_⟩
  · simpa [hy, K, Nat.card_zmod] using hermitian_horizontal_count K E quadratic y
  · have ht := algebraMap_trace_eq_sum_pow K E y
    simp [hy, quadratic, K, Finset.sum_range_succ] at ht
    intro x
    rw [add_comm (y ^ 2), ← ht]
    constructor
    · rintro hx rfl
      simp at hx
    · intro hx
      let _ := Fintype.ofFinite E
      have hpow := FiniteField.pow_card_sub_one_eq_one x hx
      rwa [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide), eq_comm] at hpow

-- The base field need not be prime: q=4 gives 64 points over its quadratic extension.
example : let L := Extension E 2 2
    Nat.card {p : L × L // p.2 ^ 4 + p.2 = p.1 ^ 5} = 64 := by
  have h := (hermitian_affine_grid E (Extension E 2 2) (finrank_extension E 2 2)).2.2
  simpa [E, GaloisField.card 2 2 (by decide)] using h

end FiniteField.HermitianEvaluationTests
