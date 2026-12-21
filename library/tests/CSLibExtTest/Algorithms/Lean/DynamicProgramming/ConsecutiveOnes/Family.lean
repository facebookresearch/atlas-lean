/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Family

/-! The empty suffix is a single completion even when the family contains empty rows. -/

namespace Cslib.Algorithms.Lean.ConsecutiveOnes.TestsFamily

example : family ([∅,∅] : List (Finset (Fin 2))) ∅ = {[]} := family_empty _

end Cslib.Algorithms.Lean.ConsecutiveOnes.TestsFamily
