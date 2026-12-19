/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.DenseFountainRecovery
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Square and rectangular random fountain checks

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003), §50.5, Exercise 50.11, p. 595 (not read; unverified), for the binary
dense-fountain model and its approximate $2^{-\Delta}$ failure probability.

Independent support: J. Fulman and L. Goldstein, [*Stein’s method and the rank distribution of random matrices over finite fields*](https://arxiv.org/pdf/1211.0504v4), arXiv:1211.0504v4 (14 May 2015), §1, Eq. (1), and proof of Theorem 1.1, reprint pp. 1 and 11.
These square and rectangular binary examples check the transposed full-rank formula; the test
values are derived here. -/

namespace Cslib.CodingTheory.DenseFountainTests

open DenseFountain Matrix Finset

private abbrev F := ZMod 2

-- With two sources and three packets the six check bits are uniform: 42 of 64 matrices work.
example : success F 2 3 = 42 / 64 := by
  rw [(success_eq F 2 3).2]
  norm_num [Fin.prod_univ_two, F, ZMod.card]

-- The zero-source empty product, underdetermined systems, and a single source.
example (Δ : ℕ) : success F 0 0 = 1 ∧ success F 2 1 = 0 ∧
    1 - success F 1 (1 + Δ) = 1 / (2 : ℝ) ^ (1 + Δ) := by
  simp [success_eq, F, ZMod.card]

-- At zero overhead, size one has success 1/2, size two has success 3/8, and every larger
-- square system has strictly less success than the size-one system.
example (k : ℕ) (hk : 2 ≤ k) : success F 1 1 = 1 / 2 ∧ success F 2 2 = 3 / 8 ∧
    success F k k < 1 / 2 := by
  have h1 : success F 1 1 = 1 / 2 := by rw [(success_eq F 1 1).2]; norm_num [F, ZMod.card]
  refine ⟨h1, ?_, ((square_success F).2 (show 1 < k by omega)).trans_eq h1⟩
  rw [(success_eq F 2 2).2]; norm_num [Fin.prod_univ_two, F, ZMod.card]

-- Repeating a check does not by itself destroy recovery; collecting only copies of one
-- equation or zero equations does, regardless of the particular source vector.
private def good : Matrix (Fin 3) (Fin 2) F := !![1, 1; 1, 0; 1, 1]
private def bad : Matrix (Fin 3) (Fin 2) F := !![1, 1; 1, 1; 0, 0]

example (x : Fin 2 → F) : (∃! y, good *ᵥ y = good *ᵥ x) ∧ ¬∃! y, bad *ᵥ y = bad *ᵥ x := by
  rw [unique_source_iff, unique_source_iff, ← mulVec_injective_iff, ← mulVec_injective_iff]
  constructor
  · exact (by decide +revert +kernel : ∀ a b, good *ᵥ a = good *ᵥ b → a = b)
  · exact fun h ↦ (by decide : (0 : Fin 2 → F) ≠ 1) (h (by decide : bad *ᵥ 0 = bad *ᵥ 1))

-- Binary bounds have no extra field-order factor: the last-factor lower bound is sharp at k=1.
example {k : ℕ} (hk : 0 < k) (Δ : ℕ) :
    1 / (2 : ℝ) ^ (Δ + 1) ≤ 1 - success F k (k + Δ) ∧
      1 - success F k (k + Δ) < 1 / (2 : ℝ) ^ Δ := by
  obtain ⟨hl, _, hu⟩ := failure_bounds F k Δ hk
  norm_num [F, ZMod.card] at hl hu ⊢
  exact ⟨hl, hu⟩

end Cslib.CodingTheory.DenseFountainTests
