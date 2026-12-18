/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.CyclicReedSolomon
import Mathlib.Algebra.Field.ZMod

/-! # Consecutive-root checks at length four over the field of five elements -/

namespace Cslib.CodingTheory.ReedSolomonTests.Cyclic

open ReedSolomon Polynomial

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev F := ZMod 5
private def nodes (i : Fin 4) : F := 2 ^ i.val
private lemma primitive_two : IsPrimitiveRoot (2 : F) 4 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide)
  intro l h0 h4
  interval_cases l <;> decide

private noncomputable abbrev P (c : Fin 4 → F) : F[X] := ∑ i, monomial i.val (c i)
private def w : Fin 4 → F := ![2, 3, 0, 4]

-- At dimension two the prescribed exponents are exactly 1 and 2: neither 0 nor 3 is forced.
private lemma evaluations : ∀ i : Fin 4,
    (P w).eval (2 ^ i.val) = (![4, 0, 0, 4] : Fin 4 → F) i := by
  simp only [P, eval_finsetSum, eval_monomial]
  decide

private lemma hw : w ∈ code nodes 2 := by
  apply (mem_code_pow_iff_roots primitive_two (by decide : 2 ≤ 4) w).2
  intro l hlo hhi
  interval_cases l
  · exact evaluations 1
  · exact evaluations 2

-- The successor permutation takes the last symbol back to the first.
example : (![3, 0, 4, 2] : Fin 4 → F) ∈ code nodes 2 := by
  have h := rotate_mem_code_pow primitive_two hw (1 : Fin 4)
  rwa [show (fun i : Fin 4 ↦ w (i + 1)) = ![3, 0, 4, 2] by decide] at h

-- The first root alone does not characterize membership at dimension two.
example : let v : Fin 4 → F := ![1, 4, 1, 4]
    (P v).IsRoot 2 ∧ v ∉ code nodes 2 := by
  intro v
  have h (x : F) : (P v).eval x = ∑ i : Fin 4, v i * x ^ i.val := by simp [P, eval_finsetSum]
  refine ⟨by rw [IsRoot, h]; decide, fun hv ↦ ?_⟩
  have hz := (mem_code_pow_iff_roots primitive_two (by decide : 2 ≤ 4) v).1 hv 2
    (by decide) (by decide)
  change (P v).eval (2 ^ 2) = 0 at hz
  rw [h] at hz
  exact (by decide : (∑ i : Fin 4, v i * (2 ^ 2) ^ i.val) ≠ 0) hz

-- No checks remain at dimension four; at dimension zero exponent four checks C(1).
example (v : Fin 4 → F) : v ∈ code nodes 4 :=
  (mem_code_pow_iff_roots primitive_two (le_refl 4) v).2 (by omega)

example : (1 : Fin 4 → F) ∉ code nodes 0 := by
  intro hv
  have hz := (mem_code_pow_iff_roots primitive_two (Nat.zero_le 4) 1).1 hv 4 (by decide) (by decide)
  simp only [IsRoot, eval_finsetSum, eval_monomial, Pi.one_apply, one_mul] at hz
  exact (by decide : (∑ i : Fin 4, ((2 : F) ^ 4) ^ i.val) ≠ 0) hz

end Cslib.CodingTheory.ReedSolomonTests.Cyclic
