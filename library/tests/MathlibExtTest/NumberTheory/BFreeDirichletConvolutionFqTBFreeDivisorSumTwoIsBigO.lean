/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumTwoIsBigO

/-!
# Tests for the two-fold divisor sum asymptotic
-/

open Polynomial Filter Asymptotics MetaMathlibExt

namespace MathlibExtTest

private abbrev BinaryPrime := {P : (ZMod 2)[X] // P.Monic ∧ Irreducible P}

-- With a constant exponent of two, this is the squarefree divisor sum over the binary field.
example :
    (fun N : ℕ => (bFreeDivisorSum (fun _ : (ZMod 2)[X] => 2) 2 N : ℝ) -
      2 ^ N * 2 *
        (∏' P : BinaryPrime,
          (1 - 3 / fqNorm P.val ^ 2 + 2 / fqNorm P.val ^ 3)) *
        ((N : ℝ) + ∑' P : BinaryPrime,
          6 * P.val.natDegree * (fqNorm P.val - 1) /
            (fqNorm P.val ^ 3 - fqNorm P.val * 3 + 2)))
      =O[atTop] fun N : ℕ => (2 : ℝ) ^ ((3 / 4 : ℝ) * (N : ℝ)) := by
  let : Nonempty BinaryPrime := ⟨⟨X, monic_X, irreducible_X⟩⟩
  have hk : kappaMin (fun _ : (ZMod 2)[X] => 2) = 2 := by
    simp [kappaMin]
  have h := bFreeDivisorSum_two_isBigO (fun _ : (ZMod 2)[X] => 2)
    (fun _ _ _ => le_rfl) (ε := 1 / 4) (by norm_num)
  rw [hk, ZMod.card] at h
  norm_num at h
  convert h using 2; ring

end MathlibExtTest
