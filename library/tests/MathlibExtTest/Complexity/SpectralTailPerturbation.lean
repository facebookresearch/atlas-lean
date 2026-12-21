/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SpectralTailPerturbation
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example := (spectral_tail_perturbation (n := 2) ∅).2.2 {0} (by simp)
  1 (by norm_num) 4 (by norm_num)
