/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QuadraticSwapLocationSyndromes
import Mathlib.Tactic

/-! # Two syndromes for restricted transpositions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4, pp. 133–134; §5.1.3, polynomial codes over fields, pp. 139–140. Vadhan studies ordinary substitution distance and finite-field codes. The two weighted checks and restricted transposition decoder are derived here. -/

open MathlibExt.InformationTheory.QuadraticSwapLocationSyndromes
namespace QuadraticSwapLocationSyndromesTest
-- Swapping values 2 and 5 at labels 1 and 4 gives first syndrome -9 and quadratic
-- syndrome -45. Their quotient is the identifying label sum five, not their difference.
private def x : Fin 3 → ℚ := ![2,5,7]
private def a : Fin 3 → ℚ := ![1,4,9]
example : dotProduct a (x ∘ Equiv.swap 0 1) - dotProduct a x = -9 ∧
    dotProduct (fun i ↦ (a i)^2) (x ∘ Equiv.swap 0 1) - dotProduct (fun i ↦ (a i)^2) x = -45 := by
  norm_num [dotProduct,x,a,Fin.sum_univ_succ,Equiv.swap_apply_def]
end QuadraticSwapLocationSyndromesTest
