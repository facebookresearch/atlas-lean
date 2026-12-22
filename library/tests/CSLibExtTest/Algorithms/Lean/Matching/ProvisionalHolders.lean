/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Matching.GaleShapley

/-! A second proposal changes a provisional holder: A and B both approach x, x prefers B.
Both the intermediate state and the final assignment must be examined. -/
namespace MatchingMarketsCollision
open Cslib.Algorithms.Lean.Matching.GaleShapley
private abbrev applicants (_ : Fin 2) := Equiv.refl (Fin 2)
private abbrev programs (_ : Fin 2) := Equiv.swap (0 : Fin 2) 1
private abbrev after (n : ℕ) := run applicants programs n (init 2)
example : (after 1).holder[(0 : Fin 2)] = some 0 := by decide +kernel
example : (after 2).holder[(0 : Fin 2)] = some 1 := by decide +kernel
example : Free (after 2) 0 := by unfold Free; decide +kernel
example : (gsMatching applicants programs) 0 = 1 ∧ (gsMatching applicants programs) 1 = 0
    := by decide +kernel
example : (galeShapley applicants programs).next[(0 : Fin 2)] = 2 ∧
    (galeShapley applicants programs).next[(1 : Fin 2)] = 1 := by decide +kernel
end MatchingMarketsCollision
