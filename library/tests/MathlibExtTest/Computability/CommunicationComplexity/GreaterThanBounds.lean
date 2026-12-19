/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.GreaterThanBounds
import Mathlib.Tactic

open MathlibExt.Computability.CommunicationComplexity

-- At inverse-polynomial error, the error precision contributes at most d times the width logarithm.
example {n : ℕ} (hn : 0 < n) (d : ℕ) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
      (P : PublicCoinProtocol (Fin (2 ^ n)) (Fin (2 ^ n)) R),
      P.cost ≤ 144 * (Nat.clog 2 (n + 1) + Nat.clog 2 n * d + 1) + 2 ∧
      ∀ a b, (P.errorProb (greaterThan n) a b : ℝ) ≤ 1 / (n : ℝ) ^ d := by
  have hε : 0 < 1 / (n : ℝ) ^ d := by positivity
  obtain ⟨R, hR, hR', P, hc, he⟩ := (greaterThan_communication_bounds hn).2 _ hε
  refine ⟨R, hR, hR', P, hc.trans ?_, he⟩
  have h : n ^ d ≤ 2 ^ (Nat.clog 2 n * d) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) d
  have ceil : ⌈1 / (1 / (n : ℝ) ^ d)⌉₊ = n ^ d := by simp [← Nat.cast_pow]
  rw [ceil]
  gcongr
  exact Nat.clog_le_of_le_pow h
