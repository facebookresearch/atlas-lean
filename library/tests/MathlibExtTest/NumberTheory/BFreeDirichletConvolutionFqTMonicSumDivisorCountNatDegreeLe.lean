/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTMonicSumDivisorCountNatDegreeLe

/-! # Tests for the summatory divisor function over finite fields -/

open Polynomial MetaMathlibExt

namespace MathlibExtTest.NumberTheory.BFreeDirichletConvolutionFqTMonicSumDivisorCountNatDegreeLe

-- The three degree contributions over the field with three elements are 1, 6 and 27.
example :
    ∑ᶠ f ∈ {f : (ZMod 3)[X] | f.Monic ∧ f.natDegree ≤ 2},
        monicDirichletConv (fun _ => (1 : ℂ)) (fun _ => 1) f = 34 := by
  rw [monic_sum_divisorCount_natDegree_le]
  norm_num [ZMod.card]

end MathlibExtTest.NumberTheory.BFreeDirichletConvolutionFqTMonicSumDivisorCountNatDegreeLe
