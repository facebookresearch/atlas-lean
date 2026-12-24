/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Ring.PythagorasNumber
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Tests for the Pythagoras number

The real numbers and the complex numbers have Pythagoras number `1`.
-/

open MathlibExt.Algebra.Ring.PythagorasNumber

namespace MathlibExtTest.Algebra.Ring.PythagorasNumber

/-- The Pythagoras number of `ℝ` is `1`. -/
example : pythagorasNumber ℝ = 1 := by
  refine le_antisymm (iInf_le_of_le 1 (iInf_le_of_le one_pos (iInf_le_of_le ?_ (by simp)))) ?_
  · intro a ha
    exact ⟨fun _ => √a, by simp [Real.sq_sqrt ha.nonneg]⟩
  · exact le_iInf fun n => le_iInf fun hn => le_iInf fun _ => by exact_mod_cast (hn : 1 ≤ n)

/-- The Pythagoras number of `ℂ` is `1`. -/
example : pythagorasNumber ℂ = 1 := by
  refine le_antisymm (iInf_le_of_le 1 (iInf_le_of_le one_pos (iInf_le_of_le ?_ (by simp)))) ?_
  · intro a _
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
    exact ⟨fun _ => z, by simp [hz]⟩
  · exact le_iInf fun n => le_iInf fun hn => le_iInf fun _ => by exact_mod_cast (hn : 1 ≤ n)

end MathlibExtTest.Algebra.Ring.PythagorasNumber
