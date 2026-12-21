/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TensorCommunicationRank
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (A : Matrix (Fin 2) (Fin 3) ℚ) (B : Matrix (Fin 0) (Fin 4) ℚ) :=
  tensor_communication_rank A B
