/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReadOnceDNFSpectralNorm
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (z : Fin 3 → BoolCube 2) :
    (∑ T : Fin 3 → Finset (Fin 2), |𝔼 x : Fin 3 → BoolCube 2,
      (if ∃ j, x j = z j then (-1:ℝ) else 1) * ∏ j, cubeChi 2 (T j) (x j)|) = 97/16 := by
  rw [read_once_dnf_spectral_norm 3 2 z]; norm_num
