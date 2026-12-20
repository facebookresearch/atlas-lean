/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ComplementaryMajorityCoefficients
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (S : Finset (Fin 6)) := (complementary_majority_coefficients 3 S).2
example := (complementary_majority_coefficients 0 ∅).1
