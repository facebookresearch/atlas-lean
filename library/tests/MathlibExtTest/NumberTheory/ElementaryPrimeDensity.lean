/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ElementaryPrimeDensity

open MetaMathlibExt

example (x : ℕ) : (x.primeCounting : ℝ) ≤ (6 : ℕ).primeCounting + (x : ℝ) / harmonic 3 :=
  primeCounting_le_factorial_sieve x 3 (by decide)
