/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.SingletonGroupTesting

/-! # Boundary and Boolean-OR checks for singleton group testing -/

open MathlibExt.Combinatorics.Coding.SingletonGroupTesting

example : Nat.clog 2 (0 + 1) = 0 ∧ decode 0 (outcome (binaryMatrix 0) ∅) = none := by decide

example : decode 1 (outcome (binaryMatrix 1) ∅) = none ∧
    decode 1 (outcome (binaryMatrix 1) {0}) = some 0 := by decide

-- The eighth item requires the extra bit; its binary label is 1000.
example : Nat.clog 2 (7 + 1) = 3 ∧ Nat.clog 2 (8 + 1) = 4 ∧
    outcome (binaryMatrix 8) {7} ⟨0, by decide⟩ = false ∧
    outcome (binaryMatrix 8) {7} ⟨3, by decide⟩ = true ∧
    decode 8 (outcome (binaryMatrix 8) {7}) = some 7 := by decide

-- Columns 1 and 3 (items 0 and 2) share the low bit: OR keeps it, unlike XOR.
example : outcome (binaryMatrix 3) {0, 2} ⟨0, by decide⟩ = true := by decide

-- Binary 111 is unused when the available labels are 0 through 4.
example : decode 4 (fun _ : Fin 3 ↦ true) = none := by decide

example (A : Fin 3 → Fin 8 → Bool) (D : (Fin 3 → Bool) → Option (Fin 8)) :
    ¬ ∀ mark : Option (Fin 8), D (outcome A mark.toFinset) = mark := by
  intro h
  exact (by decide : ¬ (8 + 1 ≤ 2 ^ 3)) (tests_lower_bound A D h).1
