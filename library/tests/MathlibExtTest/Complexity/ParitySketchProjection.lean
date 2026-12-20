/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParitySketchProjection
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 3 → ℝ) :=
  parity_sketch_projection (fun _ : Fin 2 => ({0,1} : Finset (Fin 3))) f
