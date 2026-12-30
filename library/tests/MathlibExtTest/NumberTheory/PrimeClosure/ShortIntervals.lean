/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.ShortIntervals
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.PrimeClosure

example : ∃ a L : ℝ, 1 < a ∧ 0 < L ∧ ∀ (N k : ℕ) (Y : ℝ), 1 ≤ Y →
    let V := (∏ p ∈ ⌊Y⌋₊.primesLE, (1 - (p : ℝ)⁻¹))
    |((sift (Ico 1 (N + 1)) ⌊Y⌋₊.primesLE).card : ℝ) - V * N| ≤
      L / a ^ k * V * N + (Y ^ (2 * k + 4)) ^ 2 * 2 := by
  obtain ⟨a, L, ha, hl, h⟩ := sifted_progression
  refine ⟨a, L, ha, hl, fun N k Y hy => ?_⟩
  have hh := h 1 (N + 1) one_pos (by omega) (1 : ZMod 1) isUnit_one 0 Y (by simpa using hy) k
  have he (x : ℕ) : (x : ZMod 1) = 1 := Subsingleton.elim _ _
  simpa [he, Nat.card_Ico, -Complex.ofReal_prod, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Real.norm_eq_abs] using hh
