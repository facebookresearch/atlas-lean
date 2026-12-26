/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import MathlibExt.Analysis.Calculus.TaylorCoefficientCompositionStarValueReplicateTwoEq

/-!
# Tests for nested sums of reciprocal squares

Concrete values of `ζ⋆({2}^k)` derived from both forms of
`MetaMathlibExt.starValue_replicate_two_eq`: the empty index (`k = 0`, where the zeta form uses
`ζ(0) = -1/2`), `ζ⋆({2}) = π^2/6` (`k = 1`, where `B_2 > 0`), and `ζ⋆({2, 2}) = 7π^4/360`
(`k = 2`, where `B_4 < 0`, so the absolute value in the Bernoulli form matters).
-/

namespace MathlibExtTest.Analysis.Calculus.TaylorCoefficientCompositionStarValueReplicateTwoEq

open MetaMathlibExt MultipleZeta

/-- `k = 0`, Bernoulli form: the empty index has star value `1`. -/
example : starValue (Index.replicate 0 2) (Index.replicate_isAdmissibleOrEmpty 0 le_rfl) = 1 := by
  rw [(starValue_replicate_two_eq 0).1]
  norm_num

/-- `k = 0`, zeta form: `2 (1 - 2) ζ(0) = 1` since `ζ(0) = -1/2`. -/
example :
    ((starValue (Index.replicate 0 2) (Index.replicate_isAdmissibleOrEmpty 0 le_rfl) : ℝ) : ℂ) =
      1 := by
  rw [(starValue_replicate_two_eq 0).2]
  norm_num [riemannZeta_zero]

/-- `k = 1`, Bernoulli form: `ζ⋆({2}) = π^2 / 6`, from `B_2 = 1/6`. -/
example :
    starValue (Index.replicate 1 2) (Index.replicate_isAdmissibleOrEmpty 1 le_rfl) =
      Real.pi ^ 2 / 6 := by
  rw [(starValue_replicate_two_eq 1).1]
  norm_num [bernoulli_two]
  ring

/-- `k = 1`, zeta form: `ζ⋆({2}) = ζ(2)`. -/
example :
    ((starValue (Index.replicate 1 2) (Index.replicate_isAdmissibleOrEmpty 1 le_rfl) : ℝ) : ℂ) =
      riemannZeta 2 := by
  rw [(starValue_replicate_two_eq 1).2]
  norm_num
  ring

/-- `k = 2`, Bernoulli form: `ζ⋆({2, 2}) = 7π^4 / 360`, from `B_4 = -1/30`. -/
example :
    starValue (Index.replicate 2 2) (Index.replicate_isAdmissibleOrEmpty 2 le_rfl) =
      7 * Real.pi ^ 4 / 360 := by
  have hB : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
    norm_num
  rw [(starValue_replicate_two_eq 2).1]
  norm_num [hB, Nat.factorial]
  ring

/-- `k = 2`, zeta form: `ζ⋆({2, 2}) = (7/4) ζ(4)`. -/
example :
    ((starValue (Index.replicate 2 2) (Index.replicate_isAdmissibleOrEmpty 2 le_rfl) : ℝ) : ℂ) =
      7 / 4 * riemannZeta 4 := by
  rw [(starValue_replicate_two_eq 2).2]
  norm_num
  ring

/-- Both forms agree with `ζ(4) = π^4 / 90` at `k = 2`. -/
example : (7 / 4 * riemannZeta 4 : ℂ) = ((7 * Real.pi ^ 4 / 360 : ℝ) : ℂ) := by
  rw [riemannZeta_four]
  push_cast
  ring

end MathlibExtTest.Analysis.Calculus.TaylorCoefficientCompositionStarValueReplicateTwoEq
