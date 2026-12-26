/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ConcatenatedBlockGenerator
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Multiplication that mixes the two binary coordinates of GF(4) -/

namespace Cslib.CodingTheory.BlockConcatenationTests

open BlockConcatenation Module Matrix LinearCode

private abbrev F := ZMod 2
private abbrev E := GaloisField 2 2
private noncomputable def b : Basis (Fin 2) F E :=
  finBasisOfFinrankEq F E (GaloisField.finrank 2 (by decide : 2 ≠ 0))
private noncomputable def a : E := (b 0 + b 1) / b 0
private noncomputable def outer : Matrix (Fin 1) (Fin 2) E := fun _ ↦ ![1, a]
private def inner : Matrix (Fin 2) (Fin 3) F := !![1, 0, 1; 0, 1, 1]

private lemma mix : b 0 * a = b 0 + b 1 := by
  rw [a, mul_comm, div_mul_cancel₀ _ (b.ne_zero 0)]

-- A base-field scalar would preserve the line spanned by b₀. This outer coefficient does not.
example : ∀ c : F, algebraMap F E c ≠ a := by
  intro c hc
  have h := mix
  rw [← hc, mul_comm, ← Algebra.smul_def] at h
  have he := congrArg (b.coord 1) h
  simp [Basis.coord_apply] at he

-- The row for coefficient b₀ is 101 in the systematic outer block, but 110 in its second
-- block. Multiplication by a maps coordinates (1,0) to (1,1) before inner parity is formed.
example : (fun l ↦ generator b outer inner (0, 0) (0, l)) = ![1, 0, 1] ∧
    (fun l ↦ generator b outer inner (0, 0) (1, l)) = ![1, 1, 0] := by
  constructor <;> funext l <;> fin_cases l <;>
    simp [generator, outer, inner, Fin.sum_univ_two, mix]
  decide

-- The two-bit message is preserved by the outer generator's leading 1 and the inner data pair.
example : finrank F (ofGenerator (generator b outer inner)) = 2 := by
  have ho : Function.Injective (encode outer) := by
    intro x y h
    funext i; fin_cases i
    simpa [encode, vecMul, dotProduct, outer] using congrFun h 0
  have hi : Function.Injective (encode inner) := by
    intro x y h
    funext i; fin_cases i
    · simpa [encode, vecMul, dotProduct, inner, Fin.sum_univ_two] using congrFun h 0
    · simpa [encode, vecMul, dotProduct, inner, Fin.sum_univ_two] using congrFun h 1
  exact (rank_generator b outer inner hi).2 ho

end Cslib.CodingTheory.BlockConcatenationTests
