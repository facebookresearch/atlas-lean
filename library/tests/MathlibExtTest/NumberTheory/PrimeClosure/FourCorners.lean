/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.FourCorners

open Finset MathlibExt.NumberTheory.PrimeClosure
open MathlibExt.Combinatorics.Additive.RelativeSzemeredi

example {N : ℕ} [NeZero N] {ν : ZMod N → ℝ}
    (h : IsArithLinearFormsPseudorandom (m := 1) ν 1) (hn : ∀ x, 0 ≤ ν x) :
    ∑ d, (∑ x, ν x * ν (x + d)) ^ 2 ≤ 2 * (N : ℝ) ^ 3 :=
  energy_bound le_rfl h fun x => ⟨hn x, le_rfl⟩
