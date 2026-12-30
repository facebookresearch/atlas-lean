/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Variational.HangingChain

/-!
# Tests for the energy and length of a hanging chain graph

* The constant height `c` on `[0, b]` has length `b` and energy `g * (c * b)`.
* A graph whose length is not the prescribed one does not solve the fixed-length problem.
-/

open MathlibExt.Analysis.Variational

example (b c : ℝ) : chainLength b (fun _ => c) = b := by
  simp [chainLength]

example (g b c : ℝ) : chainEnergy g b (fun _ => c) = g * (c * b) := by
  simp [chainEnergy, mul_comm]

example (g b c L : ℝ) (hL : L ≠ b) : ¬ IsFixedLengthChainMinimizer g b c c L (fun _ => c) := by
  rintro ⟨-, hlen, -⟩
  simp [chainLength] at hlen
  exact hL hlen.symm
