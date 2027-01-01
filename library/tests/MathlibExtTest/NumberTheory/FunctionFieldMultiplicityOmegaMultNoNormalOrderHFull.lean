/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FunctionFieldMultiplicityOmegaMultNoNormalOrderHFull
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Tests for multiplicity normal orders on full polynomials

The examples apply `MetaMathlibExt.omegaMult_no_normalOrder_hFull` over fields with two
and three elements, with constant and degree-dependent candidate normal orders.
-/

namespace MathlibExtTest.NumberTheory.FunctionFieldMultiplicityOmegaMultNoNormalOrderHFull

open MetaMathlibExt Polynomial UniqueFactorizationMonoid

-- The smallest admissible multiplicity gap, with a positive constant candidate.
example : ¬HasNormalOrder (ZMod 2) (hFull (ZMod 2) 2)
    (fun f => (omegaMult (ZMod 2) 3 f : ℝ)) (fun _ => 1) := by
  apply omegaMult_no_normalOrder_hFull (ZMod 2) 2 3 (by norm_num) (by norm_num)
  · intro f hf
    norm_num
  · intro f g hf hg hdeg
    exact le_rfl

-- Multiplicity divisible by the fullness parameter, with an unbounded candidate.
example : ¬HasNormalOrder (ZMod 3) (hFull (ZMod 3) 3)
    (fun f => (omegaMult (ZMod 3) 6 f : ℝ)) (fun f => (f.natDegree : ℝ)) := by
  apply omegaMult_no_normalOrder_hFull (ZMod 3) 3 6 (by norm_num) (by norm_num)
  · intro f hf
    exact Nat.cast_nonneg _
  · intro f g hf hg hdeg
    exact Nat.cast_le.mpr hdeg

-- The statistic is not identically zero over any field.
example (F : Type*) [Field F] : omegaMult F 3 ((X : F[X]) ^ 3) = 1 := by
  classical
  rw [omegaMult, ite_eq_right (pow_ne_zero 3 (X_ne_zero : (X : F[X]) ≠ 0)),
    (irreducible_X (R := F)).normalizedFactors_pow, (monic_X (R := F)).normalize_eq_self]
  simp [Finset.filter_singleton]

-- Existence of a normal order already supplies the candidate's two hypotheses.
example : ¬∃ G : (ZMod 3)[X] → ℝ,
    HasNormalOrder (ZMod 3) (hFull (ZMod 3) 2)
      (fun f => (omegaMult (ZMod 3) 4 f : ℝ)) G := by
  rintro ⟨G, hG⟩
  exact omegaMult_no_normalOrder_hFull (ZMod 3) 2 4 (by norm_num) (by norm_num)
    G hG.2.1 hG.2.2.1 hG

end MathlibExtTest.NumberTheory.FunctionFieldMultiplicityOmegaMultNoNormalOrderHFull
