/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseSignSpectrumGap
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (b : BoolCube 3 → Bool) := sparse_sign_spectrum_gap (fun x => cubeVal (b x))
  (fun x => by cases h : b x <;> norm_num)
