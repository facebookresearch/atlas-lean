/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.InteractiveInnerProductBias
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open BooleanCube MathlibExt.Computability.CommunicationComplexity

example (p : Protocol (Finset (Fin 8)) (BoolCube 8)) (short : p.depth ≤ 2) :
    256*(𝔼 S, 𝔼 y, cubeVal (p.eval S y)*cubeChi 8 S y)^2 ≤ 4 := by
  have h := interactive_inner_product_bias p
  have c : (2:ℝ)^p.depth ≤ 2^2 := pow_le_pow_right₀ (by norm_num) short
  norm_num at h c ⊢; exact h.trans c
