/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RareOverrideSpectrum
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example := (rare_override_spectrum.2 3).2.2
