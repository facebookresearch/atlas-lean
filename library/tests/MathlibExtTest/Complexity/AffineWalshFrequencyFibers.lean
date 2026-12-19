/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AffineWalshFrequencyFibers
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 2 → ℝ) (b : BoolCube 2) :=
  (affine_walsh_frequency_fibers (fun _ : Fin 2 => ({0} : Finset (Fin 1))) b f).1
