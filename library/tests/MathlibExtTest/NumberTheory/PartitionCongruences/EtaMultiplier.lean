/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.EtaMultiplier

/-!
# Eta multipliers for two matrices

Check inversion and a matrix with a nonzero Euclidean remainder.
-/

open MathlibExt.PartitionCongruences.Eta

example (z : ℂ) (hz : 0 < z.im) :
    ModularForm.eta (-1 / z) = phase (-3) * (Complex.sqrt z * ModularForm.eta z) := by
  simpa [show index 2 0 (-1) 1 0 = -3 by decide +kernel] using
    transform 2 0 (-1) 1 0 (by decide) (by decide) (by decide) (by decide) hz

example : index 12 2 1 11 6 = -5 := by decide +kernel
