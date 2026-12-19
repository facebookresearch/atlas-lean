/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ImaginaryGaussianHermite
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := (imaginary_gaussian_hermite 6 (2:ℝ)).2.1
example := (imaginary_gaussian_hermite 0 0).1 4
