/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.VaughanRanges

open MathlibExt.NumberTheory.SquarefreeBinomial

open Finset

example (P : ℕ) (z : ℕ → ℂ) :
    ∑ y ∈ Icc 1 (2 * P), window P z y = ∑ y ∈ Ioc P (2 * P), z y := by
  simpa using window_interval P (x := 1) Nat.one_pos (fun _ => 1) z
