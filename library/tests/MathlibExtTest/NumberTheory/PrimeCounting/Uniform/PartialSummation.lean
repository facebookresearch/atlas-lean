/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.PartialSummation

open Chebyshev Finset Real

#print axioms Chebyshev.primeCountingMod_error_of_weights

example {x D : ℝ} (hx : 4 ≤ x) (hl : 1 ≤ log x) (hd : 0 ≤ D)
    (h : ∀ t ∈ Set.Icc (√x) x,
      |(∑ n ∈ Icc 0 ⌊t⌋₊, primeClassWeight (0 : ZMod 1) n) - t| ≤ D * t) :
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - (∫ t in (2 : ℝ)..x, (log t)⁻¹)| ≤
      D * x + 2 / log 2 + ((log 4 + 5) / log 2 ^ 2 * √x + D / log 2 ^ 2 * x) := by
  simpa [Nat.primeCountingMod_one] using
    primeCountingMod_error_of_weights (q := 1) 0 hx hl hd (by simpa using h)
