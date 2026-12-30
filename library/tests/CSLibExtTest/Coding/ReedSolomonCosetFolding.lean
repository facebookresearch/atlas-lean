/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ReedSolomonCosetFolding
import Mathlib.Algebra.Field.ZMod

/-! # Reed–Solomon coset folding tests -/

namespace CSLibExtTest.Coding.ReedSolomonCosetFolding

open Polynomial Cslib.CodingTheory.ReedSolomon

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- `2` is a primitive fourth root of unity modulo `5`. -/
private theorem two_primitive : IsPrimitiveRoot (2 : ZMod 5) (2 * 2) := by
  refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) fun l hl hl4 => ?_
  interval_cases l <;> decide

-- The coset `⟨2⟩` of `ZMod 5` is `1, 2, 4, 3`, and its squares are `1, 4`.
example : cosetPoints 2 2 (1 : ZMod 5) 2 = ![1, 2, 4, 3] := by
  funext i
  fin_cases i <;> simp [cosetPoints_apply] <;> decide

example : poweredCosetPoints 2 2 (1 : ZMod 5) 2 = ![1, 4] := by
  funext i
  fin_cases i
  · simp [poweredCosetPoints_apply]
  · simp [poweredCosetPoints_apply]
    decide

-- The coset has four points and the powered coset two.
example : (Set.range (cosetPoints 2 2 (1 : ZMod 5) 2)).ncard = 4 :=
  (coset_folding (F := ZMod 5) 2 2 (by norm_num) (by norm_num) 1 2 one_ne_zero
    two_primitive).2.1

example : (Set.range (poweredCosetPoints 2 2 (1 : ZMod 5) 2)).ncard = 2 :=
  (coset_folding (F := ZMod 5) 2 2 (by norm_num) (by norm_num) 1 2 one_ne_zero
    two_primitive).2.2.2.2.1

-- The word of `X` on the coset, `1, 2, 4, 3`, has the components `0` and `1`.
example : cosetComponents 2 2 (1 : ZMod 5) 2 ![1, 2, 4, 3] = ![0, 1] := by
  refine (((coset_folding (F := ZMod 5) 2 2 (by norm_num) (by norm_num) 1 2 one_ne_zero
    two_primitive).2.2.2.2.2.2.2 ![1, 2, 4, 3]).2.2.2.1 ![0, 1] (fun r => ?_) fun i => ?_).symm
  · fin_cases r <;> simp [bot_lt_iff_ne_bot]
  · fin_cases i <;> simp [cosetPoints_apply] <;> decide

-- Folding a codeword of dimension `2` gives a codeword of dimension `1`, for every challenge.
example (f : Fin (2 * 2) → ZMod 5) (hf : f ∈ code (cosetPoints 2 2 (1 : ZMod 5) 2) (2 * 1))
    (z : ZMod 5) : cosetFold 2 2 1 2 f z ∈ code (poweredCosetPoints 2 2 (1 : ZMod 5) 2) 1 :=
  (((coset_folding (F := ZMod 5) 2 2 (by norm_num) (by norm_num) 1 2 one_ne_zero
    two_primitive).2.2.2.2.2.2.2 f).2.2.2.2 1 (by norm_num) hf).2 z

/-- `-1` is a primitive square root of unity in `ℚ`. -/
private theorem neg_one_primitive : IsPrimitiveRoot (-1 : ℚ) (2 * 1) := by
  simpa using IsPrimitiveRoot.neg_one (R := ℚ) 0 (by norm_num)

-- Over the infinite field `ℚ`, the coset `1, -1` has two points.
example : (Set.range (cosetPoints 2 1 (1 : ℚ) (-1))).ncard = 2 :=
  (coset_folding_of_field 2 1 (by norm_num) (by norm_num) 1 (-1) one_ne_zero
    neg_one_primitive).2.1

-- The word `3, 1` of `2 + X` on that coset has the components `2` and `1`.
example : cosetComponents 2 1 (1 : ℚ) (-1) ![3, 1] = ![C 2, C 1] := by
  refine (((coset_folding_of_field 2 1 (by norm_num) (by norm_num) 1 (-1) one_ne_zero
    neg_one_primitive).2.2.2.2.2.2.2 ![3, 1]).2.2.2.1 ![C 2, C 1] (fun r => ?_)
    fun i => ?_).symm
  · fin_cases r <;> exact degree_C_lt
  · fin_cases i <;> simp [cosetPoints_apply, Fin.sum_univ_two] <;> norm_num

end CSLibExtTest.Coding.ReedSolomonCosetFolding
