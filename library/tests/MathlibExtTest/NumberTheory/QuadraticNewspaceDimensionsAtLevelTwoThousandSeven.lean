/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticNewspaceDimensionsAtLevelTwoThousandSeven

import Mathlib

open Finset

example : ((range 669).filter fun x ↦ (x ^ 2 + 1 * x + 1) % 669 = 0) = {262, 406} :=
  MetaMathlibExt.quadratic_newspace_dimensions_at_level_two_thousand_seven.1
