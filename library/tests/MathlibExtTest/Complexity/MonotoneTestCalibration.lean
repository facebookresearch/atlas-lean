/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MonotoneTestCalibration
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open StatMech in
example (A : Set (ConfigSpace (Fin 2))) (h : IsIncreasing A) (y : A.Nonempty) (n : Aᶜ.Nonempty) :=
  (monotone_test_calibration A h y n).2 (1/2) ⟨by norm_num, by norm_num⟩
