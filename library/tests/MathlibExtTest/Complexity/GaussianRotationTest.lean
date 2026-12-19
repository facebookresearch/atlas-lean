/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianRotationTest
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open MeasureTheory
example (A : Set (Fin 3 → ℝ)) (hm : MeasurableSet A) (t : ℝ) :=
  (gaussian_rotation_test 3 A hm).2 t 4 (by decide)
