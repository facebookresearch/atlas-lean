/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.PrimeWindow

open Finset MathlibExt.NumberTheory.PrimeClosure
open MathlibExt.Combinatorics.Additive.DenseModel

example {w b : ℕ} (hw : 1 ≤ w) (hb : Reduced (primorial w) b) :
    ∃ K : ℕ, ∀ (N : ℕ) [NeZero N], K ≤ N →
      arithCutNorm 1 ((window (Ico (6 * N / 10) (9 * N / 10))
        (primeWeight (primorial w) b) : ZMod N → ℝ) -
        window (Ico (6 * N / 10) (9 * N / 10)) (fun _ => 1)) ≤ 4 / (w : ℝ) := by
  obtain ⟨K, h⟩ := window_cut hw hb (c := 1) zero_le_one le_rfl
  refine ⟨10 * K, ?_⟩
  intro N _ hn
  simpa using h N (6 * N / 10) (9 * N / 10) (by omega) (by omega) (by omega)
