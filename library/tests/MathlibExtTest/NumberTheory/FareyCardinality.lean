/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FareyCardinality
import Mathlib.Tactic.NormNum

open Farey Finset

example : (fareySeq 5).length = 11 := by
  rw [length_fareySeq (by decide)]; decide +kernel

#print axioms card_pos_den_layer
#print axioms length_fareySeq
