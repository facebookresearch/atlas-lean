/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoisyLabelAgreement
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (n : ℕ) (F G : BoolCube n → Fin 4) :=
  (noisy_label_agreement F G (1/3) (by constructor <;> norm_num)).2
