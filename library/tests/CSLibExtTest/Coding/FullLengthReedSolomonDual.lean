/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.FullLengthReedSolomonDual
import Mathlib.Algebra.Field.ZMod

/-! # Tests for full-length Reed–Solomon duality -/

namespace Cslib.CodingTheory.ReedSolomon

variable {F : Type*} [Field F] {q : ℕ}

/-- **Half-rate self-duality.** On a field of even order, evaluating on every point makes the
half-dimensional code equal to its Euclidean dual. -/
example (α : Fin q ≃ F) (hq : Even q) : (code α (q / 2)).dual = code α (q / 2) := by
  rw [dual_code_fullLength α (Nat.div_le_self _ _)]
  congr 1
  have := Nat.two_mul_div_two_of_even hq
  omega

example (α : Fin q ≃ F) : (code α 0).dual = code α q := by
  simpa using dual_code_fullLength α (Nat.zero_le q)

example (α : Fin q ≃ F) : (code α q).dual = code α 0 := by
  simpa using dual_code_fullLength α (le_refl q)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Shortened counterexample.** Two distinct evaluation points over `𝔽₅` give a length-two
repetition code. Its all-one word has dot product `2` with itself, so it is not self-dual. -/
example : let α : Fin 2 → ZMod 5 := ![0, 1]; (code α 1).dual ≠ code α 1 := by
  intro α heq
  let w : Fin 2 → ZMod 5 := encode α 1
  have hw : w ∈ code α 1 := encode_mem_code α (by simp)
  have hw' : w ∈ (code α 1).dual := by rwa [heq]
  have hz := LinearCode.mem_dual.mp hw' w hw
  have htwo : (2 : ZMod 5) = 0 := by simpa [w, encode, dotProduct, Fin.sum_univ_two] using hz
  exact (by decide : (2 : ZMod 5) ≠ 0) htwo

end Cslib.CodingTheory.ReedSolomon
