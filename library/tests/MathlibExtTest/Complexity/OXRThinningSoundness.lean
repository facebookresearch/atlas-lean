/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OXRThinningSoundness
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 5 → ℝ) (unit : ∀ x, |f x| ≤ 1) (mean : (𝔼 x, f x) = 0)
    (small : ∀ J : Finset (Fin 5), J.Nonempty → J.card ≤ 3 → |boolFourierCoeff 5 f J| ≤ 1/4) :=
  oxr_thinning_soundness f unit mean (1/2) (1/4) (by norm_num) (by norm_num) (by norm_num) small
